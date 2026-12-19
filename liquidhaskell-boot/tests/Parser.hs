{-# LANGUAGE DeriveDataTypeable  #-}
{-# LANGUAGE DoAndIfThenElse     #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Simple test suite to test the parser.
--
-- Run as:
--
--  $ stack test :liquidhaskell-parser

module Main where

import           Control.Monad (unless)
import           Data.Data
import           Data.Char (isSpace)
import           Data.Generics.Aliases
import           Data.Generics.Schemes

import           Language.Fixpoint.Types.Spans
import qualified Language.Haskell.Liquid.Parse           as LH
import qualified Language.Fixpoint.Types                 as F
import           Language.Haskell.Liquid.UX.CmdLine      (shellWords)
import qualified Language.Haskell.Liquid.Types.Specs as Specs
import qualified Liquid.GHC.API as GHC

import           Text.Megaparsec.Error
import           Text.Megaparsec.Pos

import           Test.Tasty
import           Test.Tasty.HUnit
import           Test.Tasty.Runners.AntXML

-- ---------------------------------------------------------------------

-- | Test suite entry point, returns exit failure if any test fails.
main :: IO ()
main = do
  defaultMainWithIngredients (antXMLRunner:defaultIngredients) tests

tests :: TestTree
tests =
  testGroup "ParserTests"
    [ testSucceeds
    , testSpecP
    , testCoinductionSyntax
    , testSpecAggregation
    , testReservedAliases
    , testFails
    , testErrorReporting
    , testShellWords
    , testLiftedSpecRoundTrip
    ]

-- | Tests for 'shellWords', which is used to parse LIQUIDHASKELL_OPTS.
-- Regression test for https://github.com/ucsd-progsys/liquidhaskell/issues/1990
testShellWords :: TestTree
testShellWords = testGroup "shellWords"
  [ testCase "empty string yields no tokens" $
      shellWords "" @?= []
  , testCase "single flag" $
      shellWords "--ple" @?= ["--ple"]
  , testCase "multiple space-separated flags" $
      shellWords "--ple --reflection" @?= ["--ple", "--reflection"]
  , testCase "flag with value" $
      shellWords "--smtsolver z3" @?= ["--smtsolver", "z3"]
  , testCase "multiple flags with leading/trailing spaces" $
      shellWords "  --ple  --reflection  " @?= ["--ple", "--reflection"]
  , testCase "double-quoted value preserves spaces" $
      shellWords "--smtsolver \"my z3\"" @?= ["--smtsolver", "my z3"]
  , testCase "single-quoted value preserves spaces" $
      shellWords "--smtsolver 'my z3'" @?= ["--smtsolver", "my z3"]
  ]

-- Test that the top level production works, each of the sub-elements will be tested separately
testSpecP :: TestTree
testSpecP =
  testGroup "specP"
    [ testCase "assume" $
       parseSingleSpec "assume foo :: a -> a " @?==
          "assume foo :: lq_tmp$db##0:a -> a"

    , testCase "assert" $
       parseSingleSpec "assert myabs :: Int -> PosInt" @?==
          "assert myabs :: lq_tmp$db##0:Int -> PosInt"

    , testCase "autosize" $
       parseSingleSpec "autosize List" @?==
            "autosize List"

    , testCase "axiomatize" $
       parseSingleSpec "axiomatize fibA" @?==
            "reflect fibA"

    , testCase "reflect" $
       parseSingleSpec "reflect map" @?==
            "reflect map"

    , testCase "measure HMeas" $
       parseSingleSpec "measure isAbs" @?==
          "measure isAbs"

    , testCase "measure Meas" $
       parseSingleSpec "measure fv :: Expr -> (Set Bndr)" @?==
          "measure fv :: lq_tmp$db##0:Expr -> (Set Bndr)"

    , testCase "infixl" $
       parseSingleSpec "infixl 9 +++" @?==
            "fixity"

    , testCase "infixr" $
       parseSingleSpec "infixr 9 +++" @?==
            "fixity"

    , testCase "infix" $
       parseSingleSpec "infix 9 +++" @?==
            "fixity"

    , testCase "inline" $
       parseSingleSpec "inline eqelems" @?==
            "inline eqelems"

    , testCase "bound PBound" $
       parseSingleSpec "bound Foo = true" @?==
          "bound Foo forall [] . [] =  true"

    , testCase "class measure" $
       parseSingleSpec "class measure sz :: forall a. a -> Int" @?==
            "class measure sz :: forall a . lq_tmp$db##0:a -> Int"

    , testCase "instance measure" $
       parseSingleSpec "instance measure sz :: MList a -> Int" @?==
            "instance  measure sz :: lq_tmp$db##0:(MList a) -> Int"

    , testCase "instance" $
       parseSingleSpec "instance VerifiedNum Int where\n  - :: x:Int -> y:Int -> OkInt {x - y} " @?==
          "instance (VerifiedNum Int) where\n    - :: x:Int -> y:Int -> (OkInt {x - y})"

    , testCase "class" $
       parseSingleSpec "class Sized s where\n  size :: forall a. x:s a -> {v:Nat | v = sz x}" @?==
            "class  (Sized s) where\n    size :: forall a . x:s a -> {v : Nat | v == sz x}"

    , testCase "data variance" $
       parseSingleSpec "data variance IO bivariant" @?==
          "data variance IO Bivariant"

    , testCase "data" $
       parseSingleSpec "data Bob = B {foo :: Int}" @?==
          "data Bob  [] =\n    | B :: forall . foo : Int -> *"

    , testCase "newtype" $
       parseSingleSpec "newtype Foo = Bar {x :: Nat}" @?==
          "newtype data Foo  [] =\n            | Bar :: forall . x : Nat -> *"

    , testCase "invariant" $
       parseSingleSpec "invariant {v:Tree a | 0 <= ht v}" @?==
            "invariant {v : (Tree a) | 0 <= ht v}"

    , testCase "using" $
       parseSingleSpec "using (Tree a) as  {v:Tree a   | 0 <= height v}" @?==
            "using (Tree a) as {v : (Tree a) | 0 <= height v}"

    , testCase "type" $
       parseSingleSpec "type PosInt = {v: Int | v >= 0}" @?==
            "type PosInt  =  {v : Int | v >= 0}"

    , testCase "predicate" $
       parseSingleSpec "predicate Pos X  = X > 0" @?==
            "predicate Pos X  =  X > 0"

    , testCase "expression" $
       parseSingleSpec "expression Avg Xs = ((sumD Xs) / (lenD Xs))" @?==
          "predicate Avg Xs  =  sumD Xs /. lenD Xs"

    , testCase "expression with integer literals in a division" $
       parseSingleSpec "expression Half = 1 / 2" @?==
          "predicate Half  =  1.0 /. 2.0"

    , testCase "expression with a negated integer literal in a division" $
       parseSingleSpec "expression Third X = X / (-3)" @?==
          "predicate Third X  =  X /. (-3.0)"

    , testCase "expression with integer literals under * in a division" $
       parseSingleSpec "expression Q = 2 * 3 / 4" @?==
          "predicate Q  =  (2.0 * 3.0) /. 4.0"

    , testCase "expression with integer literals under + in a division" $
       parseSingleSpec "expression Q = (1 + 1) / 2" @?==
          "predicate Q  =  (1.0 + 1.0) /. 2.0"

    , testCase "expression with a function application in a division" $
       parseSingleSpec "expression Q X = (f 1) / 2" @?==
          "predicate Q X  =  f 1 /. 2.0"

    , testCase "embed" $
       parseSingleSpec "embed Set as Set_Set" @?==
          "embed Set as Set_Set"

    , testCase "qualif" $
       parseSingleSpec "qualif Foo(v:Int) { v < 0 }" @?==
          "qualif Foo(v: int) { v < 0 } // defined at <test>:1:8"

    , testCase "lazyvar" $
       parseSingleSpec "lazyvar z" @?==
          "lazyvar z"

    , testCase "lazy" $
       parseSingleSpec "lazy eval" @?==
          "lazy eval"

    , testCase "default parser (Asrts)" $
       parseSingleSpec " assumeIndices :: t:ByteStringNE -> s:BS.ByteString -> [OkPos t s]" @?==
            "assumeIndices :: t:ByteStringNE -> s:BS.ByteString -> [(OkPos t s)]"
    ]

-- ---------------------------------------------------------------------

-- Test that coinductive annotations are parsed correctly.
testCoinductionSyntax :: TestTree
testCoinductionSyntax =
  testGroup "coinduction syntax"
    [ testCase "codata with type parameter" $
        assertParses "codata Stream a"

    , testCase "copredicate" $
        assertParses "copredicate allPos"

    , testCase "colemma with refinement signature" $
        assertParses
          "colemma upPos :: n:{Int | n > 0} -> {allPos (up n)}"

    , testCase "codata requires an uppercase type constructor" $
        assertParseFails "codata stream a"

    , testCase "copredicate requires a target" $
        assertParseFails "copredicate"

    , testCase "colemma requires a signature" $
        assertParseFails "colemma upPos"

    -- Verify that annotations produce their dedicated BPspec constructors.
    , testCase "codata constructs Codata AST" $
        assertSingleSpecAST "codata Stream a" $ \spec ->
          case spec of
            LH.Codata (_, params) -> do
              length params @?= 1
              F.showpp spec @?= "codata Stream a"
            _ -> assertFailure "Expected Codata constructor"

    , testCase "copredicate constructs Copredicate AST" $
        assertSingleSpecAST "copredicate allPos" $ \spec ->
          case spec of
            LH.Copredicate _ ->
              F.showpp spec @?= "copredicate allPos"
            _ -> assertFailure "Expected Copredicate constructor"

    , testCase "colemma constructs Colemma AST with signature" $
        assertSingleSpecAST
          "colemma upPos :: n:{Int | n > 0} -> {allPos (up n)}" $
          \spec ->
            case spec of
              LH.Colemma _ ->
                assertBool "Colemma signature should be retained"
                  ("::" `elem` words (F.showpp spec))
              _ -> assertFailure "Expected Colemma constructor"

    ]

assertParses :: String -> Assertion
assertParses src =
  case LH.singleSpecP (initialPos "<test>") src of
    Left err -> assertFailure (errorBundlePretty err)
    Right _  -> pure ()

assertParseFails :: String -> Assertion
assertParseFails src =
  case LH.singleSpecP (initialPos "<test>") src of
    Left _  -> pure ()
    Right _ -> assertFailure "Expected parsing to fail"

-- Parse a specification and apply an assertion to its resulting AST.
assertSingleSpecAST :: String -> (LH.BPspec -> Assertion) -> Assertion
assertSingleSpecAST src check =
  case LH.singleSpecP (initialPos "<test>") src of
    Left err   -> assertFailure (errorBundlePretty err)
    Right spec -> check spec

-- ---------------------------------------------------------------------

-- Test that coinductive annotations survive BPspec-to-Spec conversion.
testSpecAggregation :: TestTree
testSpecAggregation =
  testGroup "coinduction specification aggregation"
    [ testCase "codata is retained with its parameters" $
        assertParsedSpec "codata Stream a" $ \spec ->
          case Specs.codataTypes spec of
            [(_, params)] -> length params @?= 1
            _ -> assertFailure "Expected one codata declaration"

    , testCase "copredicate is retained" $
        assertParsedSpec "copredicate allPos" $ \spec ->
          length (Specs.copredicates spec) @?= 1

    , testCase "colemma is retained with its signature" $
        assertParsedSpec "colemma upPos :: n:{Int | n > 0} -> {allPos (up n)}" $ \spec -> do
          length (Specs.colemmas spec) @?= 1
          length (Specs.sigs spec) @?= 1
    ]

-- Parse one annotation and convert it into the generic specification AST.
assertParsedSpec :: String -> (Specs.BareSpecParsed -> Assertion) -> Assertion
assertParsedSpec src check =
  case LH.singleSpecP (initialPos "<test>") src of
    Left err -> assertFailure (errorBundlePretty err)
    Right parsed ->
      let (_, spec) = LH.hsSpecificationP (GHC.mkModuleName "ParserTest") [parsed]
      in check spec

-- ---------------------------------------------------------------------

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

-- ---------------------------------------------------------------------

-- Test that haskell functions having the same name as liquidhaskell keywords are parsed correctly
testReservedAliases :: TestTree
testReservedAliases =
  testGroup "reserved aliases"
    [ testCase "assume" $
       parseSingleSpec "assume :: Int -> Bool " @?==
            "assume :: lq_tmp$db##0:Int -> Bool"

    , testCase "assert" $
       parseSingleSpec "assert :: Int -> Bool " @?==
            "assert :: lq_tmp$db##0:Int -> Bool"

    , testCase "autosize" $
       parseSingleSpec "autosize :: Int -> Bool " @?==
            "autosize :: lq_tmp$db##0:Int -> Bool"

    , testCase "axiomatize" $
       parseSingleSpec "axiomatize :: Int -> Bool " @?==
            "axiomatize :: lq_tmp$db##0:Int -> Bool"

    , testCase "reflect" $
       parseSingleSpec "reflect :: Int -> Bool " @?==
            "reflect :: lq_tmp$db##0:Int -> Bool"

    , testCase "measure" $
       parseSingleSpec "measure :: Int -> Bool " @?==
            "measure :: lq_tmp$db##0:Int -> Bool"

    , testCase "define 1" $
       parseSingleSpec "define :: Int -> Bool " @?==
            "define :: lq_tmp$db##0:Int -> Bool"

    , testCase "defined" $
       parseSingleSpec "defined :: Int -> Bool " @?==
            "defined :: lq_tmp$db##0:Int -> Bool"

    , testCase "inline" $
       parseSingleSpec "inline :: Int -> Bool " @?==
            "inline :: lq_tmp$db##0:Int -> Bool"

    , testCase "bound" $
       parseSingleSpec "bound :: Int -> Bool " @?==
            "bound :: lq_tmp$db##0:Int -> Bool"

    , testCase "invariant" $
       parseSingleSpec "invariant :: Int -> Bool " @?==
            "invariant :: lq_tmp$db##0:Int -> Bool"

    , testCase "predicate" $
       parseSingleSpec "predicate :: Int -> Bool " @?==
            "predicate :: lq_tmp$db##0:Int -> Bool"

    , testCase "expression" $
       parseSingleSpec "expression :: Int -> Bool " @?==
            "expression :: lq_tmp$db##0:Int -> Bool"

    , testCase "embed" $
       parseSingleSpec "embed :: Int -> Bool " @?==
            "embed :: lq_tmp$db##0:Int -> Bool"

    , testCase "qualif" $
       parseSingleSpec "qualif :: Int -> Bool " @?==
            "qualif :: lq_tmp$db##0:Int -> Bool"

    , testCase "codata" $
       parseSingleSpec "codata :: Int -> Bool " @?==
          "codata :: lq_tmp$db##0:Int -> Bool"

    , testCase "copredicate" $
       parseSingleSpec "copredicate :: Int -> Bool " @?==
          "copredicate :: lq_tmp$db##0:Int -> Bool"

    , testCase "colemma" $
       parseSingleSpec "colemma :: Int -> Bool " @?==
          "colemma :: lq_tmp$db##0:Int -> Bool"
    ]

-- ---------------------------------------------------------------------

testSucceeds :: TestTree
testSucceeds =
  testGroup "Should succeed"
    [ testCase "x :: Int" $
       parseSingleSpec "x :: Int" @?==
          "x :: Int"

    , testCase "x :: a" $
       parseSingleSpec "x :: a" @?==
          "x :: a"

    , testCase "x :: a -> a" $
       parseSingleSpec "x :: a -> a" @?==
          "x :: lq_tmp$db##0:a -> a"

    , testCase "x :: Int -> Int" $
       parseSingleSpec "x :: Int -> Int" @?==
          "x :: lq_tmp$db##0:Int -> Int"

    , testCase "k:Int -> Int" $
       parseSingleSpec "x :: k:Int -> Int" @?==
          "x :: k:Int -> Int"

    , testCase "k:Int -> B (k + 1)" $
       parseSingleSpec "x :: k:Int -> B (k + 1)" @?==
          "x :: k:Int -> (B {k + 1})"

    , testCase "unicode :: " $
       parseSingleSpec "assume foo ∷ a -> a " @?==
          parseSingleSpec "assume foo :: a -> a "

    , testCase "unicode -> " $
       parseSingleSpec "assume foo :: a → b " @?==
          parseSingleSpec "assume foo :: a -> b "

    , testCase "unicode => " $
       parseSingleSpec "assume foo :: a ⇒ b " @?==
          parseSingleSpec "assume foo :: a => b "

    , testCase "mixed unicode operators 1 " $
       parseSingleSpec "assume foo ∷ a → a " @?==
          parseSingleSpec "assume foo :: a -> a "

    , testCase "mixed unicode operators 2 " $
       parseSingleSpec "assume foo ∷ a → b ⇒ c " @?==
          parseSingleSpec "assume foo :: a -> b => c "

    , testCase "type spec 1 " $
       parseSingleSpec "type IncrListD a D = [a]<{\\x y -> (x+D) <= y}>" @?==
          "type IncrListD a D  =  [a]<\\x##2 _ -> {y##3 : LIQUID$dummy | x##2 + D <= y##3}>"

    , testCase "type spec 2 " $
       parseSingleSpec "takeL :: Ord a => x:a -> [a] -> [{v:a|v<=x}]" @?==
          "takeL :: LIQUID$dummy:(Ord a) -> x:a -> lq_tmp$db##1:[a] -> [{v : a | v <= x}]"

    , testCase "type spec 3" $
       parseSingleSpec "bar :: t 'Nothing" @?==
          "bar :: t Nothing"

    , testCase "type spec 4" $
       parseSingleSpec "mapKeysWith :: (Ord k2) => (a -> a -> a) -> (k1->k2) -> OMap k1 a -> OMap k2 a" @?==
          "mapKeysWith :: LIQUID$dummy:(Ord k2) -> lq_tmp$db##2:(lq_tmp$db##3:a -> lq_tmp$db##4:a -> a) -> lq_tmp$db##6:(lq_tmp$db##7:k1 -> k2) -> lq_tmp$db##9:(OMap k1 a) -> (OMap k2 a)"

    , testCase "type spec 5 " $
       parseSingleSpec (unlines $
         [ "data Tree [ht] a = Nil"
         , "            | Tree { key :: a"
         , "                   , l   :: Tree {v:a | v < key }"
         , "                   , r   :: Tree {v:a | key < v }"
         , "                   }" ])
        @?==
    --      "data Tree [ht] [a] =\n    | Tree :: forall a . key : a ->l : (Tree {v : a | v < key}) ->r : (Tree {v : a | key < v}) -> *\n    | Nil :: forall a . -> *"
          "data Tree [ht] [a] = \
           \     | Nil :: forall a . -> * \
           \     | Tree :: forall a . key : a ->l : (Tree {v : a | v < key}) ->r : (Tree {v : a | key < v}) -> *"

    , testCase "type spec 6" $
       parseSingleSpec "type AVLL a X    = AVLTree {v:a | v < X}" @?==
         "type AVLL a X  =  (AVLTree {v : a | v < X})"

    , testCase "type spec 7" $
       parseSingleSpec "type AVLR a X    = AVLTree {v:a |X< v} " @?==
         "type AVLR a X  =  (AVLTree {v : a | X < v})"

    , testCase "type spec 8 " $
       parseSingleSpec (unlines $
      [ "assume (++) :: forall <p :: a -> Bool, q :: a -> Bool, r :: a -> Bool>."
      , "  {x::a<p> |- a<q> <: {v:a| x <= v}} "
      , "  {a<p> <: a<r>} "
      , "  {a<q> <: a<r>} "
      , "  Ord a => OList (a<p>) -> OList (a<q>) -> OList a<r> "])
        @?==
          -- "assume (++) :: forall <p :: a -> Bool, q :: a -> Bool, r :: a -> Bool> .\n               (Ord a) =>\n               {x :: {VV : a<p> | true} |- {VV : a<q> | true} <: {v : a | x <= v}} =>\n               {|- {VV : a<p> | true} <: {VV : a<r> | true}} =>\n               {|- {VV : a<q> | true} <: {VV : a<r> | true}} =>\n               lq_tmp$db##13:(OList {VV : a<p> | true}) -> lq_tmp$db##15:(OList {VV : a<q> | true}) -> (OList {VV : a<r> | true})"
         (unlines
           [ "assume (++) :: forall <p##1##23 :: a -> Bool, q##1##23 :: a -> Bool, r##1##23 :: a -> Bool>."
           , "               (Ord a) =>"
           , "               {x :: a<p##1##23> |- a<q##1##23> <: {v : a | x <= v}} =>"
           , "               {|- a<p##1##23> <: a<r##1##23>} =>"
           , "               {|- a<q##1##23> <: a<r##1##23>} =>"
           , "               lq_tmp$db##13:(OList a<p##1##23>) -> lq_tmp$db##15:(OList a<q##1##23>) -> (OList a<r##1##23>)"
         ])
    , testCase "type spec 9" $
       parseSingleSpec (unlines $
          [ "data AstF f <ix :: AstIndex -> Bool>"
          , "  = Lit Int    (i :: AstIndex<ix>)"
          , "  | Var String (i :: AstIndex<ix>)"
          , "  | App (fn :: f) (arg :: f)"
          , "  | Paren (ast :: f)" ])
          @?==
            unlines
              [ "data AstF [f] ="
              , "  | App :: forall f . fn : f ->arg : f -> *"
              , "  | Lit :: forall f . lq_tmp$db##2 : Int ->i : (AstIndex <_<ix>>) -> *"
              , "  | Paren :: forall f . ast : f -> *"
              , "  | Var :: forall f . lq_tmp$db##4 : String ->i : (AstIndex <_<ix>>) -> *"
              ]

    , testCase "type spec 10" $
       parseSingleSpec "assume     :: b:_ -> a -> {v:a | b} " @?==
          "assume :: b:{VV : _ | $HOLE} -> lq_tmp$db##0:a -> {v : a | b}"

    , testCase "type spec 11" $
       parseSingleSpec (unlines $
          [ "app :: forall <p :: Int -> Bool, q :: Int -> Bool>. "
          , "       {Int<q> <: Int<p>}"
          , "       {x::Int<q> |- {v:Int| v = x + 1} <: Int<q>}"
          , "       (Int<p> -> ()) -> x:Int<q> -> ()" ])
          @?==
 --            "app :: forall <p :: Int -> Bool, q :: Int -> Bool> .\n       {|- (Int <{VV : _<q> | true}>) <: (Int <{VV : _<p> | true}>)} =>\n       {x :: (Int <{VV : _<q> | true}>) |- {v : Int | v == x + 1} <: (Int <{VV : _<q> | true}>)} =>\n       lq_tmp$db##8:(lq_tmp$db##9:(Int <{VV : _<p> | true}>) -> ()) -> x:(Int <{VV : _<q> | true}>) -> ()"
            (unlines
              [ "app :: forall <p##1##15 :: Int -> Bool, q##1##15 :: Int -> Bool>."
              , "       {|- (Int <_<q##1##15>>) <: (Int <_<p##1##15>>)} =>"
              , "       {x :: (Int <_<q##1##15>>) |- {v : Int | v == x + 1} <: (Int <_<q##1##15>>)} =>"
              , "       lq_tmp$db##8:(lq_tmp$db##9:(Int <_<p##1##15>>) -> ()) -> x:(Int <_<q##1##15>>) -> ()"
            ])

    , testCase "type spec 12" $
       parseSingleSpec (unlines $
          [ " ssum :: forall<p :: a -> Bool, q :: a -> Bool>. "
          , "         {{v:a | v == 0} <: a<q>}"
          , "         {x::a<p> |- {v:a | x <= v} <: a<q>}"
          , "         xs:[{v:a<p> | 0 <= v}] -> {v:a<q> | len xs >= 0 && 0 <= v } "])
          @?==
            -- "ssum :: forall <p :: a -> Bool, q :: a -> Bool> .\n        {|- {v : a | v == 0} <: {VV : a<q> | true}} =>\n        {x :: {VV : a<p> | true} |- {v : a | x <= v} <: {VV : a<q> | true}} =>\n        xs:[{v : a<p> | 0 <= v}] -> {v : a<q> | len xs >= 0\n                                                && 0 <= v}"
           (unlines
              [ "ssum :: forall <p##1##16 :: a -> Bool, q##1##16 :: a -> Bool>."
              , "        {|- {v : a | v == 0} <: a<q##1##16>} =>"
              , "        {x :: a<p##1##16> |- {v : a | x <= v} <: a<q##1##16>} =>"
              , "        xs:[{v : a<p##1##16> | 0 <= v}] -> {v : a<q##1##16> | len xs >= 0"
              , "                                                              && 0 <= v}"
           ])
    , testCase "type spec 13" $
       -- removing duplicate conjuncts also affects the order in which the
       -- surviving conjuncts are returned
       parseSingleSpec (unlines $
          [ " predicate ValidChunk V XS N "
          , " = if len XS == 0 "
          , "     then (len V == 0) "
          , "     else (((1 < len XS && 1 < N) => (len V  < len XS)) "
          , "       && ((len XS <= N ) => len V == 1)) "])
          @?==
          unlines
          [ "predicate ValidChunk V  XS  N  = "
          , "  if len XS == 0 "
          , "     then len V == 0"
          , "     else (1 < len XS && 1 < N => len V < len XS)"
          , "          && (len XS <= N => len V == 1)"
          ]


    , testCase "type spec 14" $
       parseSingleSpec "assume (=*=.) :: Arg a => f:(a -> b) -> g:(a -> b) -> (r:a -> {f r == g r}) -> {v:(a -> b) | f == g}" @?==
            "assume (=*=.) :: LIQUID$dummy:(Arg a) -> f:(lq_tmp$db##1:a -> b) -> g:(lq_tmp$db##3:a -> b) -> lq_tmp$db##5:(r:a -> {VV : _ | f r == g r}) -> lq_tmp$db##6:a -> b"

    , testCase "type spec 15" $
       parseSingleSpec "sort :: (Ord a) => xs:[a] -> OListN a {len xs}" @?==
           "sort :: LIQUID$dummy:(Ord a) -> xs:[a] -> (OListN a {len xs})"

    , testCase "type spec 16" $
       parseSingleSpec " ==. :: x:a -> y:{a| x == y} -> {v:b | v ~~ x && v ~~ y } " @?==
            "==. :: x:a -> y:{y : a | x == y} -> {v : b | v ~~ x\n                                             && v ~~ y}"

    , testCase "type spec 17" $
       parseSingleSpec "measure snd :: (a,b) -> b" @?==
            "measure snd :: lq_tmp$db##0:(a, b) -> b"

    , testCase "type spec 18" $
       parseSingleSpec "returnST :: xState:a \n             -> ST <{\\xs xa v -> (xa = xState)}> a s " @?==
           "returnST :: xState:a -> (ST <\\xs##1 xa##2 _ -> {v##3 : LIQUID$dummy | xa##2 == xState}> a s)"

    , testCase "type spec 19" $
       parseSingleSpec "makeq :: l:_ -> r:{ _ | size r <= size l + 1} -> _ " @?==
           "makeq :: l:{VV : _ | $HOLE} -> r:{r : _ | size r <= size l + 1} -> {VV : _ | $HOLE}"

    , testCase "type spec 21" $
       parseSingleSpec "newRGRef :: forall <p :: a -> Bool, r :: a -> a -> Bool >.\n   e:a<p> ->\n  e2:a<r e> ->\n  f:(x:a<p> -> y:a<r x> -> {v:a<p> | (v = y)}) ->\n IO (RGRef <p, r> a)" @?==
            -- "newRGRef :: forall <p :: a -> Bool, r :: a a -> Bool> .\n            e:{VV : a<p> | true} -> e2:{VV : a<r e> | true} -> f:(x:{VV : a<p> | true} -> y:{VV : a<r x> | true} -> {v : a<p> | v == y}) -> (IO (RGRef <{VV : _<p> | true}, {VV : _<r> | true}> a))"
            (unlines [ "newRGRef :: forall <p##1##20 :: a -> Bool, r##1##20 :: a a -> Bool>."
                     , "            e:a<p##1##20> -> e2:a<r##1##20 e> -> f:(x:a<p##1##20> -> y:a<r##1##20 x> -> {v : a<p##1##20> | v == y}) -> (IO (RGRef <_<p##1##20>, _<r##1##20>> a))"
                     ]
            )
    , testCase "type spec 21" $
       parseSingleSpec "cycle        :: {v: [a] | len(v) > 0 } -> [a]" @?==
            "cycle :: v:{v : [a] | len v > 0} -> [a]"

    , testCase "type spec 22" $
       parseSingleSpec "cons :: x:a -> _ -> {v:[a] | hd v = x} " @?==
         "cons :: x:a -> lq_tmp$db##0:{VV : _ | $HOLE} -> {v : [a] | hd v == x}"

    , testCase "type spec 23" $
       parseSingleSpec "set :: a:Vector a -> i:Idx a -> a -> {v:Vector a | vlen v = vlen a}" @?==
         "set :: a:(Vector a) -> i:(Idx a) -> lq_tmp$db##0:a -> {v : (Vector a) | vlen v == vlen a}"

    , testCase "type spec 24" $
       parseSingleSpec "assume GHC.Prim.+#  :: x:GHC.Prim.Int# -> y:GHC.Prim.Int# -> {v: GHC.Prim.Int# | v = x + y}" @?==
         "assume GHC.Prim.+# :: x:GHC.Prim.Int# -> y:GHC.Prim.Int# -> {v : GHC.Prim.Int# | v == x + y}"

    , testCase "type spec 25" $
       parseSingleSpec " measure isEVar " @?==
         "measure isEVar"

    , testCase "type spec 26" $
       parseSingleSpec (unlines $
         [ "data List a where"
         , "    Nil  :: List a "
         , "    Cons :: listHead:a -> listTail:List a -> List a  "])
        @?==
            "data List  [a] =\n    | Cons :: forall a . listHead : a ->listTail : (List a) -> (List a)\n    | Nil :: forall a . -> (List a)"

    , testCase "type spec 27" $
       parseSingleSpec (unlines $
         [ "data List2 a b <p :: a -> Bool> where"
         , "    Nil2  :: List2 a "
         , "    Cons2 :: listHead:a -> listTail:List a -> List2 a b"])
        @?==
           "data List2  [a, b] = \
            \  | Cons2 :: forall a b . listHead : a ->listTail : (List a) -> (List2 a b) \
            \  | Nil2 :: forall a b . -> (List2 a)"

    , testCase "type spec 28" $
       parseSingleSpec (unlines $
         [ "data Ev :: Peano -> Prop where"
         , "  EZ  :: Prop (Ev Z)"
         , "  ESS :: n:Peano -> Prop (Ev n) -> Prop (Ev (S (S n)))"
         ])
        @?==
            "data Ev  [] =\n    | ESS :: forall . n : Peano ->lq_tmp$db##4 : (Prop (Ev n)) -> (Prop (Ev (S (S n))))\n    | EZ :: forall . -> (Prop (Ev Z))"

    , testCase "type spec 29" $
       parseSingleSpec (unlines $
         [ "measure fst :: (a,b) -> a"
         , "  fst (a,b) = a"
         ])
        @?==
            "measure fst :: lq_tmp$db##0:(a, b) -> a\n        fst (GHC.Internal.Tuple.(,)a b) = a"
    ]

-- ---------------------------------------------------------------------

testFails :: TestTree
testFails =
  testGroup "Does fail"
    [ testCase "Maybe k:Int -> Int" $
          parseSingleSpec "x :: Maybe k:Int -> Int" @?==
            unlines
              [ "<test>:1:13:"
              , "  |"
              , "1 | x :: Maybe k:Int -> Int"
              , "  |             ^"
              , "unexpected ':'"
              , "expecting \"->\", \"=>\", '/', '→', '⇒', bareTyArgP, end of input, mmonoPredicateP, or monoPredicateP"
              ]

    , testCase "type t = Nat (type aliases should start with upper case)" $
          parseSingleSpec "type t = Nat" @?==
            unlines
              [ "<test>:1:6:"
              , "  |"
              , "1 | type t = Nat"
              , "  |      ^"
              , "unexpected 't'"
              , "expecting aliasP"
              ]

    ]


-- ---------------------------------------------------------------------

testErrorReporting :: TestTree
testErrorReporting =
  testGroup "Error reporting"
    [ testCase "assume mallocForeignPtrBytes :: n:Nat -> IO (ForeignPtrN a n " $
          parseSingleSpec "assume mallocForeignPtrBytes :: n:Nat -> IO (ForeignPtrN a n " @?==
            unlines
              [ "<test>:1:45:"
              , "  |"
              , "1 | assume mallocForeignPtrBytes :: n:Nat -> IO (ForeignPtrN a n "
              , "  |                                             ^"
              , "unexpected '('"
              , "expecting \"->\", \"=>\", '→', '⇒', bareTyArgP, end of input, mmonoPredicateP, or predicatesP"
              ]
    , testCase "Missing |" $
          parseSingleSpec "ff :: {v:Nat  v >= 0 }" @?==
            unlines
              [ "<test>:1:17:"
              , "  |"
              , "1 | ff :: {v:Nat  v >= 0 }"
              , "  |                 ^^"
              , "unexpected \">=\""
              , "expecting \"->\", \"<:\", \"=>\", '|', '→', '⇒', bareTyArgP, mmonoPredicateP, or monoPredicateP"
              ]
    ]

-- ---------------------------------------------------------------------

-- | Parse a single type signature containing LH refinements. To be
-- used in the REPL.
--
parseSingleSpec :: String -> String
parseSingleSpec src =
  case LH.singleSpecP (initialPos "<test>") src of
    Left err  -> errorBundlePretty err
    Right res -> F.showpp res -- show (dummyLocs res)

gadtSpec :: String
gadtSpec = unlines
  [ "data Ev where"
  , "   EZ  :: {v:Ev | prop v = Ev Z}"
  , " | ESS :: n:Peano -> {v:Ev | prop v = Ev n} -> {v:Ev | prop v = Ev (S (S n)) }"
  ]

deSpace :: String -> String
deSpace = filter (not . isSpace)

(@?==) :: HasCallStack => String -> String -> Assertion
actual @?== expected =
  assertEqualModuloSpace expected actual

assertEqualModuloSpace :: HasCallStack => String -> String -> Assertion
assertEqualModuloSpace expected actual =
  unless (deSpace expected == deSpace actual) (assertFailure msg)
  where
    msg =
      "expected (modulo whitespace):\n" ++ unlines (map ("  | " ++) (lines expected)) ++ "\n" ++
      " but got (modulo whitespace):\n" ++ unlines (map ("  | " ++) (lines actual))

------------------------------------------------------------------------

dummyLocs :: (Data a) => a -> a
dummyLocs = everywhere (mkT posToDummy)
  where
    posToDummy :: SourcePos -> SourcePos
    posToDummy _ = dummyPos "Fixpoint.Types.dummyLoc"

-- ---------------------------------------------------------------------
