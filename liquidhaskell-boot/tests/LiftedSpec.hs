module LiftedSpec (tests) where

import           Test.Tasty
import           Test.Tasty.HUnit

import           Text.Megaparsec (initialPos, errorBundlePretty)

import qualified Language.Haskell.Liquid.Parse as LH
import qualified Language.Haskell.Liquid.Types.Specs as Specs

-- Test that coinduction declarations survive LiftedSpec conversion.
tests :: TestTree
tests =
  testGroup "LiftedSpec"
    [ testLiftedSpecRoundTrip
    ]

-- Test that coinduction declarations survive LiftedSpec conversion.
testLiftedSpecRoundTrip :: TestTree
testLiftedSpecRoundTrip =
  testGroup "coinduction LiftedSpec round-trip"
    [ testCase "codata survives round-trip" $
        assertSingleSpecAST "codata Stream a" $ \spec ->
          case spec of
            LH.Codata codata -> do
              let bare = (mempty :: Specs.BareSpecLHName)
                    { Specs.codataTypes = [codata] }
                  restored =
                    Specs.unsafeFromLiftedSpec (Specs.toLiftedSpec bare)
              Specs.codataTypes restored @?= [codata]
            _ -> assertFailure "Expected Codata constructor"

    , testCase "copredicate survives round-trip" $
        assertSingleSpecAST "copredicate allPos" $ \spec ->
          case spec of
            LH.Copredicate predicate -> do
              let bare = (mempty :: Specs.BareSpecLHName)
                    { Specs.copredicates = [predicate] }
                  restored =
                    Specs.unsafeFromLiftedSpec (Specs.toLiftedSpec bare)
              Specs.copredicates restored @?= [predicate]
            _ -> assertFailure "Expected Copredicate constructor"

    , testCase "colemma survives round-trip" $
        assertSingleSpecAST
          "colemma upPos :: n:{Int | n > 0} -> {allPos (up n)}" $
          \spec ->
            case spec of
              LH.Colemma (lemma, _) -> do
                let bare = (mempty :: Specs.BareSpecLHName)
                      { Specs.colemmas = [lemma] }
                    restored =
                      Specs.unsafeFromLiftedSpec (Specs.toLiftedSpec bare)
                Specs.colemmas restored @?= [lemma]
              _ -> assertFailure "Expected Colemma constructor"
    ]

-- Parse a specification and apply an assertion to its resulting AST.
assertSingleSpecAST :: String -> (LH.BPspec -> Assertion) -> Assertion
assertSingleSpecAST src check =
  case LH.singleSpecP (initialPos "<test>") src of
    Left err   -> assertFailure (errorBundlePretty err)
    Right spec -> check spec
