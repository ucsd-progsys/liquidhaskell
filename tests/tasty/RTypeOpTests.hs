{-# LANGUAGE OverloadedStrings #-}

module RTypeOpTests(rTypeOpTests) where

import qualified Language.Fixpoint.Types as F
import qualified Language.Haskell.Liquid.Parse as LH
import Language.Haskell.Liquid.Types.RType (PVarBV(PV), RTypeBV(RAllP, RAllT))
import Language.Haskell.Liquid.Types.RTypeOp (parsedToBareType)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertFailure, testCase, (@?=))

rTypeOpTests :: [TestTree]
rTypeOpTests = [testGroup "RTypeOp" [testPredicateParameter]]

-- | When substituting @global ↦ x@ in
--     @forall a \<p :: x:a -> a -> Bool\>. {v:Int | v == global}@
-- the current implementation freshens the predicate parameter @x@, yielding
--     @forall a \<p :: x':a -> a -> Bool\>. {v:Int | v == x}@.
-- This renaming must also change the corresponding entry in @pargs@
-- from @(a, x, EVar x)@ to @(a, x', EVar x')@.
testPredicateParameter :: TestTree
testPredicateParameter = testCase "freshen a declared predicate parameter and its identity expression" $
  case LH.singleSpecP (F.dummyPos "<test>") spec of
    Left err -> assertFailure (show err)
    Right (LH.Assm (_, ty)) ->
      case F.subst1 (parsedToBareType (F.val ty)) ("global", F.EVar "x") of
        RAllT _ (RAllP (PV _ _ [(_, x, e)]) body) _ -> do
          assertBool "parameter is fresh" (x /= "x")
          e @?= F.EVar x
          F.syms body @?= F.syms (F.EVar "x" :: F.Expr)
        _ -> assertFailure "expected a predicate with one parameter"
    Right _ -> assertFailure "expected an assumption"
  where
    spec = "assume foo :: forall a <p :: x:a -> a -> Bool>. {v:Int | v == global}"
