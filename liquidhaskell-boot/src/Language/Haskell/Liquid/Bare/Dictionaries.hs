{-# LANGUAGE OverloadedStrings #-}

-- | This module finds the class dictionaries that Haskell definitions use, in
-- order to reject lifting those definitions to the logic when @--typeclass@ is
-- not used (#2443).
--
-- Without @--typeclass@, the translation to the logic erases the dictionaries.
-- Two calls that only differ in the instance would become the same term, and
-- could be proved equal even if they give different results. So every
-- definition that is lifted to the logic has to be checked before it is
-- translated: the ones of @reflect@, @measure@ and @inline@ with
-- 'checkNonEmbeddedDicts', and the types of the ones of @opaque-reflect@ with
-- 'nonEmbeddedDictParams'.
module Language.Haskell.Liquid.Bare.Dictionaries
  ( checkNonEmbeddedDicts
  , nonEmbeddedDictParams
  , nonEmbeddedDictMsg
  ) where

import qualified Data.HashMap.Strict                    as M
import qualified Data.List                              as L
import           GHC.Core.Predicate                     (classifyPredType, Pred(ClassPred), isEqualityClass, isIPClass)
import qualified Language.Fixpoint.Types                as F
import qualified Language.Haskell.Liquid.GHC.Misc       as GM
import           Language.Haskell.Liquid.Types.Errors
import           Language.Haskell.Liquid.Types.Types
import           Language.Haskell.Liquid.UX.Config
import qualified Liquid.GHC.API                         as Ghc
import qualified Text.PrettyPrint.HughesPJ              as PJ

-- | Without @--typeclass@, rejects the definition of the given name if it uses
-- the dictionary of a class that is not embedded.
checkNonEmbeddedDicts :: F.PPrint a => Config -> LogicMap -> F.Located a -> Ghc.CoreExpr -> Either Error ()
checkNonEmbeddedDicts cfg lmap x e
  | not (typeclass cfg)
  , d : _ <- typesOfNonEmbeddedDicts lmap e
  = Left $ ErrHMeas (GM.sourcePosSrcSpan $ F.loc x) (F.pprint $ F.val x) (nonEmbeddedDictMsg d)
  | otherwise
  = Right ()

-- | The types of the dictionaries that a definition uses, except for the ones
-- of embedded classes like 'Eq', 'Ord' and 'Num'.
--
-- A dictionary is used if it is passed as an argument, or if a function is
-- mentioned without the dictionaries that it takes, as in @r = k@, where GHC
-- passes the dictionary of @r@ to @k@ without a lambda, or as in @r = app k@,
-- where @app@ takes a function with a class constraint.
--
-- The dictionaries passed to functions with a definition in the logic, like the
-- one of 'Foldable' with @define length x = len x@, are left out, since the
-- logic uses that definition instead of the function.
--
-- The call stacks passed to 'error' are left out, since a call to 'error' is only
-- accepted if it is not reachable. This is not the case of 'undefined', and the
-- code that catches its exception can depend on the call stack. The local
-- bindings that are not used otherwise are left out too, as they might only
-- build the dictionaries passed to these functions.
typesOfNonEmbeddedDicts :: LogicMap -> Ghc.CoreExpr -> [Ghc.Type]
typesOfNonEmbeddedDicts lmap e =
  L.nubBy Ghc.eqType $ filter isNonEmbeddedDict (map Ghc.exprType args) ++ missing
  where
    (args, missing) = go e

    -- The arguments and variables in an expression, and the types of the
    -- dictionaries that the functions in it are not given.
    go :: Ghc.CoreExpr -> ([Ghc.CoreExpr], [Ghc.Type])
    go e'@Ghc.App{}         = ([], missingDicts e') <> goApp e'
    go e'@Ghc.Var{}         = ([], missingDicts e') <> goApp e'
    go (Ghc.Lam _ b)        = go b
    go (Ghc.Let (Ghc.NonRec x e') body)
      | x `elem` [ y | Ghc.Var y <- fst used ] = go e' <> used
      | otherwise = used
      where used = go body
    go (Ghc.Let b body)     = foldMap go (Ghc.rhssOfBind b) <> go body
    go (Ghc.Case s _ _ alts) = go s <> foldMap go (Ghc.rhssOfAlts alts)
    go (Ghc.Cast b _)       = go b
    go (Ghc.Tick _ b)       = go b
    go _                    = mempty

    goApp (Ghc.App f a)
      | Ghc.Type _ <- a     = goApp f
      | Ghc.Coercion _ <- a = goApp f
      | ignoresDicts f, Ghc.isPredTy (Ghc.exprType a) = goApp f
      | otherwise           = ([a], []) <> goApp f <> go a
    goApp e'@Ghc.Var{}      = ([e'], [])
    goApp e'                = go e'

    -- This looks at the type of the function instead of the type of the
    -- application, since the applications of lifted local functions might not
    -- have type arguments, and 'Ghc.exprType' panics on them.
    missingDicts e' = case Ghc.collectArgs e' of
      (Ghc.Var f, as) ->
        filter isNonEmbeddedDict $
          drop (length (filter (not . Ghc.isTypeArg) as)) (paramTypes (Ghc.varType f))
      _ -> []

    ignoresDicts f = case fst (Ghc.collectArgs f) of
      Ghc.Var v -> F.symbol v == "GHC.Internal.Err.error" || F.symbol v `M.member` lmSymDefs lmap
      _         -> False

-- | The types of the dictionary parameters of a type, except for the ones of
-- embedded classes, as in @k :: C a => Maybe a -> Int@. They can come after
-- other parameters, as in @n :: Int -> forall a. C a => Maybe a -> Int@.
nonEmbeddedDictParams :: Ghc.Type -> [Ghc.Type]
nonEmbeddedDictParams = filter isNonEmbeddedDict . paramTypes

-- | The types of all the parameters of a type, including the dictionaries.
paramTypes :: Ghc.Type -> [Ghc.Type]
paramTypes t = case Ghc.splitFunTys (snd (Ghc.splitForAllTyCoVars t)) of
  ([], _)   -> []
  (ts, res) -> map Ghc.irrelevantMult ts ++ paramTypes res

-- | Whether this is the type of a dictionary of a class that is not embedded.
--
-- Implicit parameters, like the one of 'HasCallStack', are included, since the
-- result of a function can depend on them. Equalities are not, since there is
-- no choice of evidence for them.
isNonEmbeddedDict :: Ghc.Type -> Bool
isNonEmbeddedDict ty = case classifyPredType ty of
  ClassPred cls _ -> not (isEqualityClass cls || GM.isEmbeddedDictType ty)
  _               -> False

nonEmbeddedDictMsg :: Ghc.Type -> PJ.Doc
nonEmbeddedDictMsg d = PJ.vcat $
  PJ.text ("It uses the dictionary of `" ++ GM.showPpr d ++ "`, which cannot be used in the logic without --typeclass.")
  : [ PJ.text "Add {-@ LIQUID \"--typeclass\" @-} to reflect it." | not (isImplicitParam d) ]

-- | Implicit parameters are not supported in specifications, not even with
-- @--typeclass@.
isImplicitParam :: Ghc.Type -> Bool
isImplicitParam ty = case classifyPredType ty of
  ClassPred cls _ -> isIPClass cls
  _               -> False
