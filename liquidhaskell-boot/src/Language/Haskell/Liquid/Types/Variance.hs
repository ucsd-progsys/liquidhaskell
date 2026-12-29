{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DeriveGeneric      #-}
{-# LANGUAGE DerivingVia        #-}

{-# OPTIONS_GHC -Wno-incomplete-patterns #-} -- TODO(#1918): Only needed for GHC <9.0.1.
{-# OPTIONS_GHC -Wno-orphans #-}

module Language.Haskell.Liquid.Types.Variance (
  Variance(..), VarianceInfo, makeTyConVariance, flipVariance
  ) where

import Prelude hiding (error)
import Control.DeepSeq
import Data.Data     hiding (TyCon)
import GHC.Generics
import Data.Binary
import Data.Hashable
import Text.PrettyPrint.HughesPJ

import           Data.Maybe                (fromJust)
import qualified Data.List               as L
import qualified Data.HashSet            as S

import qualified Language.Fixpoint.Types as F

import qualified Language.Haskell.Liquid.GHC.Misc as GM
import           Liquid.GHC.API        as Ghc hiding (Binary, text)

type VarianceInfo = [Variance]

data Variance = Invariant | Bivariant | Contravariant | Covariant
              deriving (Eq, Data, Show, Generic)
              deriving Hashable via Generically Variance

flipVariance :: Variance -> Variance
flipVariance Invariant     = Invariant
flipVariance Bivariant     = Bivariant
flipVariance Contravariant = Covariant
flipVariance Covariant     = Contravariant

instance Semigroup Variance where
  Bivariant     <> _         = Bivariant
  _             <> Bivariant = Bivariant
  Invariant     <> v         = v
  v             <> Invariant = v
  Covariant     <> v         = v
  Contravariant <> v         = flipVariance v

instance Monoid Variance where
  mempty = Bivariant

instance Binary Variance
instance NFData Variance
instance F.PPrint Variance where
  pprintTidy _ = text . show



makeTyConVariance :: TyCon -> VarianceInfo
makeTyConVariance tyCon = varSignToVariance <$> tvs
  where
    tvs = GM.tyConTyVarsDef tyCon

    -- This function and 'dataConsOfTyCon' both expand type synonyms before
    -- traversing the types, to ensure they agree on which type constructors
    -- occur in them.
    -- See Note [Synonyms in field types]
    varsigns = if Ghc.isTypeSynonymTyCon tyCon
                  then go True (Ghc.expandTypeSynonyms $ fromJust $ Ghc.synTyConRhs_maybe tyCon)
                  else L.nub $ concatMap goDCon $ Ghc.tyConDataCons tyCon

    varSignToVariance v = case filter (\p -> GM.showPpr (fst p) == GM.showPpr v) varsigns of
                            []       -> Invariant
                            [(_, b)] -> if b then Covariant else Contravariant
                            _        -> Bivariant


    goDCon dc = concatMap (go True . Ghc.expandTypeSynonyms . irrelevantMult) (Ghc.dataConOrigArgTys dc)

    go pos (FunTy _ _ t1 t2) = go (not pos) t1 ++ go pos t2
    go pos (ForAllTy _ t)    = go pos t
    go pos (TyVarTy v)       = [(v, pos)]
    go pos (AppTy t1 t2)     = go pos t1 ++ go pos t2
    go pos (TyConApp c' ts)
       | tyCon == c'
       = []

-- NV fix that: what happens if we have mutually recursive data types?
-- now just provide "default" Bivariant for mutually rec types.
-- but there should be a finer solution
       | mutuallyRecursive tyCon c'
       = concatMap (goTyConApp pos Bivariant) ts
       | otherwise
       = concat $ zipWith (goTyConApp pos) (makeTyConVariance c') ts

    go _   (LitTy _)       = []
    go _   (CoercionTy _)  = []
    go pos (CastTy t _)    = go pos t

    goTyConApp _   Invariant     _ = []
    goTyConApp pos Bivariant     t = goTyConApp pos Contravariant t ++ goTyConApp pos Covariant t
    goTyConApp pos Covariant     t = go pos       t
    goTyConApp pos Contravariant t = go (not pos) t

    mutuallyRecursive c c' = c `S.member` dataConsOfTyCon c'


dataConsOfTyCon :: TyCon -> S.HashSet TyCon
dataConsOfTyCon = dcs S.empty
  where
    -- This function and 'makeTyConVariance' both expand type synonyms before
    -- traversing the types, to ensure they agree on which type constructors
    -- occur in them.
    -- See Note [Synonyms in field types]
    dcs vis c                 = mconcat $ go vis <$> [Ghc.expandTypeSynonyms (irrelevantMult t) | dc <- Ghc.tyConDataCons c, t <- Ghc.dataConOrigArgTys dc]
    go  vis (FunTy _ _ t1 t2) = go vis t1 `S.union` go vis t2
    go  vis (ForAllTy _ t)    = go vis t
    go  _   (TyVarTy _)       = S.empty
    go  vis (AppTy t1 t2)     = go vis t1 `S.union` go vis t2
    go  vis (TyConApp c ts)
      | c `S.member` vis
      = S.empty
      | otherwise
      = S.insert c (mconcat $ go vis <$> ts) `S.union` dcs (S.insert c vis) c
    go  _   (LitTy _)       = S.empty
    go  _   (CoercionTy _)  = S.empty
    go  vis (CastTy t _)    = go vis t

{- Note [Synonyms in field types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Think of the type constructors as the nodes of a graph, with an edge from @A@
to @B@ when @B@ occurs in the type of a field of @A@. No such graph is built.
'makeTyConVariance' follows its edges by recursion, depth first, and relies on
'dataConsOfTyCon' to tell it which edges lead into a cycle. The graph has a
cycle wherever types are recursive.

The two functions have to agree on what the edges are. Left to themselves
they would not agree on the edges out of a type synonym.

* 'dataConsOfTyCon' looks only at the fields of data constructors. A synonym
  has no data constructors, so the function finds nothing and concludes that
  the synonym leads nowhere.
* 'makeTyConVariance' has a separate case for a synonym, which looks at its
  right hand side. So it concludes that the synonym leads to whatever type
  constructors appear there.

Here the second field of @Node@ goes through two synonyms.

> type Fs a = [F a]
> type Ts a = Fs a
> data F a = Node a (Ts a) | Leaf a

If that field were traversed as written, @Ts a@, 'makeTyConVariance' would go
from @F@ to @Ts@, on to @Fs@ and back to @F@, a cycle. 'dataConsOfTyCon'
would see no edge from @Ts@ to @Fs@, so it would not report the cycle, and the
recursion would go round it for ever.

So both functions expand the synonyms in every type with 'expandTypeSynonyms'
before traversing it, and neither then meets a synonym inside a type. The
second field of @Node@ reads @[F a]@, with @F@ under the list constructor. The
recursion stops there, as @F@ is the constructor it started from.

See tests/pos/SynonymOfSynonymParam.hs.
-}
