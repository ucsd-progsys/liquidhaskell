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



-- | The variance of each parameter of a type constructor, from the
-- positions at which the parameters occur in the fields of its constructors.
--
-- Note [Synonyms in field types]
-- ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
-- Field types are expanded before the walk, here and in 'dataConsOfTyCon'.
-- The walk stops at a reference to the constructor itself and treats a
-- reference to a mutually recursive constructor as bivariant, and both
-- tests compare constructors as written.  A field whose type goes through a
-- synonym of a synonym, as in
--
-- > type Fs a = [F a]
-- > type Ts a = Fs a
-- > data F a = Node a (Ts a) | Leaf a
--
-- passes neither: the walk from @F@ reaches @Ts@, follows its right-hand
-- side to @Fs@, and from there to @F@ again, while 'dataConsOfTyCon' finds
-- only @Ts@ reachable from @F@, which has no constructors to look into, so
-- @Fs@ and @F@ are not mutually recursive and the walk recurses for ever.
-- Expanded, the field reads @[F a]@ and the walk stops at @F@.  A type with
-- no parameter was spared only because the 'zipWith' over its arguments
-- never forced the recursive call.
makeTyConVariance :: TyCon -> VarianceInfo
makeTyConVariance tyCon = varSignToVariance <$> tvs
  where
    tvs = GM.tyConTyVarsDef tyCon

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

