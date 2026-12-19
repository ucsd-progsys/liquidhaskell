{-# LANGUAGE GADTs #-}

{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

module FPinProposedSyntax where

import Language.Haskell.Liquid.ProofCombinators


--------------------------------------------------------------------------------
-- Common definitions
--------------------------------------------------------------------------------

{-@ codata Stream a @-}
data Stream a = SCons
  { sheadS :: a
  , stailS :: Stream a
  }

{-@ inline scons @-}
scons :: a -> Stream a -> Stream a
scons = SCons

{-@ reflect smap @-}
smap :: (a -> b) -> Stream a -> Stream b
smap f (SCons x xs) = SCons (f x) (smap f xs)

{-@ reflect compose @-}
compose :: (b -> c) -> (a -> b) -> a -> c
compose f g x = f (g x)

--------------------------------------------------------------------------------
-- Coinductive stream equality
--------------------------------------------------------------------------------

-- Greatest-fixed-point equality over streams.
-- Recursive occurrence is positive, under conjunction.

{-@ copredicate streamEq @-}
streamEq :: Eq a => Stream a -> Stream a -> Bool
streamEq (SCons x xs) (SCons y ys) =
  x == y && streamEq xs ys


--------------------------------------------------------------------------------
-- 1. Map fusion: ordinary recursion vs. colemma
--
-- Sources:
--   Mastorou, Papaspyrou, and Vazou (2022), Coinduction Inductively,
--   Sections 1.2-1.3.
--
-- EXPECTED:
--   mapFusion   : REJECT (UNGUARDED RECURSION ON CODATA).
--   mapFusionCo : ACCEPT (COINDUCTIVE PROOF).
--
-- The ordinary recursive proof must not use codata tails as
-- well-founded decreasing arguments. The colemma counterpart
-- establishes the same property through finite-prefix induction.
--------------------------------------------------------------------------------

{-@ mapFusion
      :: Eq c
      => f:(b -> c)
      -> g:(a -> b)
      -> xs:Stream a
      -> {streamEq (smap f (smap g xs))
                   (smap (compose f g) xs)}
  @-}
mapFusion :: Eq c => (b -> c) -> (a -> b) -> Stream a -> Proof
mapFusion f g (SCons _ xs) = mapFusion f g xs

{-@ colemma mapFusionCo
      :: Eq c
      => f:(b -> c)
      -> g:(a -> b)
      -> xs:Stream a
      -> {streamEq (smap f (smap g xs))
                   (smap (compose f g) xs)}
  @-}
mapFusionCo :: Eq c => (b -> c) -> (a -> b) -> Stream a -> Proof
mapFusionCo f g (SCons _ xs) = mapFusionCo f g xs


--------------------------------------------------------------------------------
-- 2. Unguarded falseStream proving False
--
-- Sources:
--   Mastorou, Papaspyrou, and Vazou (2022), Coinduction Inductively,
--   Section 1.3.
--
-- EXPECTED: REJECT (INVALID COLEMMA TARGET).
--
-- False is not a declared copredicate.
-- The rejection concerns the invalid target; colemma
-- recursion is handled through finite-prefix induction.
--------------------------------------------------------------------------------

{-@ colemma falseStream :: Stream a -> {false} @-}
falseStream :: Stream a -> Proof
falseStream (SCons _ xs) = falseStream xs


--------------------------------------------------------------------------------
-- 3. Vacuous mapFusion' via falseStream
--
-- EXPECTED: REJECT (INVALID DEPENDENCY; SECONDARY DIAGNOSTIC SUPPRESSED).
--
-- Attempts to establish a valid coinductive property using
-- the invalid falseStream proof.
--------------------------------------------------------------------------------

{-@ colemma mapFusion'
      :: Eq c
      => f:(b -> c)
      -> g:(a -> b)
      -> xs:Stream a
      -> {streamEq (smap f (smap g xs))
                   (smap (compose f g) xs)}
  @-}
mapFusion' :: Eq c => (b -> c) -> (a -> b) -> Stream a -> Proof
mapFusion' _ _ xs = falseStream xs


--------------------------------------------------------------------------------
-- 4. Valid copredicate target with a failing finite-prefix proof
--
-- EXPECTED: REJECT (COLEMMA ERROR: FINITE-PREFIX PROOF FAILURE).
--
-- streamEq is a valid copredicate. However, the claimed
-- property is false: the streams differ at their first elements.
--
-- A finite prefix of depth 1 already exposes this mismatch.
-- This explains the failed proof, but is not a requirement
-- for the compiler to produce a specialized diagnostic.
--
-- This distinguishes an invalid colemma proof from an
-- invalid colemma target.
--------------------------------------------------------------------------------

{-@ colemma unequalHeads
:: xs:Stream Int
-> {streamEq (SCons 0 xs) (SCons 1 xs)}
@-}
unequalHeads :: Stream Int -> Proof
unequalHeads _ = ()


--------------------------------------------------------------------------------
-- 5. Unguarded GADT equality witness falseProp
--
-- Sources:
--   Mastorou, Papaspyrou, and Vazou (2022), Coinduction Inductively,
--   Section 3.0.
--
-- EXPECTED: REJECT (TERMINATION ERROR).
--
-- EqC1 is codata. Following its recursive witness without
-- producing a codata constructor cannot justify termination.
--------------------------------------------------------------------------------

data Proposition a = EqC1 (Stream a) (Stream a)

{-@ codata EqC1 a @-}
{-@ data EqC1 a where
      EqRefl1 :: x:a
              -> xs:Stream a
              -> ys:Stream a
              -> Ix (EqC1 a) (EqC1 xs ys)
              -> Ix (EqC1 a) (EqC1 (scons x xs) (scons x ys))
  @-}
data EqC1 a where
  EqRefl1 :: a -> Stream a -> Stream a -> EqC1 a -> EqC1 a

{-@ falseProp :: xs:Stream a
              -> ys:Stream a
              -> Ix (EqC1 a) (EqC1 xs ys)
              -> {false}
  @-}
falseProp :: Stream a -> Stream a -> EqC1 a -> Proof
falseProp _ _ (EqRefl1 _ xs ys p) = falseProp xs ys p


--------------------------------------------------------------------------------
-- 6. Same-argument recursion under reflection
--
-- Sources:
--   Liquid Haskell PR #2771, "Check refinements of reflected
--   non-terminating definitions (#2301)".
--
-- EXPECTED:
--   rep          : ACCEPT (PRODUCTIVE CORECURSION).
--   sameArgFalse : REJECT (TERMINATION ERROR).
--
-- Constructor-guarded recursion on codata is permitted.
-- Unchanged-argument recursion without a constructor is not.
--------------------------------------------------------------------------------

{-@ codata RepeatedList a @-}
data RepeatedList a
  = RCons a (RepeatedList a)
  | RNil

{-@ reflect rep @-}
rep :: a -> RepeatedList a
rep x = RCons x (rep x)

{-@ type FalseProof = {v:() | false} @-}

{-@ reflect sameArgFalse @-}
{-@ sameArgFalse :: x:Int -> FalseProof @-}
sameArgFalse :: Int -> ()
sameArgFalse x = sameArgFalse x


--------------------------------------------------------------------------------
-- 7. Unbounded skipping in corecursion (filterStream)
--
-- Sources:
--   Danielsson (2010), Beating the Productivity Checker Using Embedded
--   Languages, Section 2.
--   Leino and Moskal (2014), Coinduction Simply.
--
-- EXPECTED: REJECT (PRODUCTIVITY ERROR).
--
-- The otherwise branch recursively calls filterStream without
-- producing a constructor. It can skip forever on an input
-- containing no matching elements.
--------------------------------------------------------------------------------

{-@ reflect filterStream @-}
filterStream :: (a -> Bool) -> Stream a -> Stream a
filterStream p (SCons x xs)
  | p x       = SCons x (filterStream p xs)
  | otherwise = filterStream p xs


--------------------------------------------------------------------------------
-- 8. Negative recursive occurrence in a copredicate
--
-- Sources:
--   Leino and Moskal (2014), Coinduction Simply.
--
-- EXPECTED: REJECT (NON-MONOTONE COPREDICATE).
--
-- The recursive occurrence appears under Boolean negation.
-- This violates the positivity requirement for copredicates.
--------------------------------------------------------------------------------

{-@ copredicate badCopredicate @-}
badCopredicate :: Stream a -> Bool
badCopredicate (SCons _ xs) =
  not (badCopredicate xs)


--------------------------------------------------------------------------------
-- 9. Reflected consumer over potentially infinite codata (slength)
--
-- Source:
--   Liquid Haskell issue #2773, Facundo Dominguez's Nov 26 comment.
--
-- EXPECTED:
--   ones    : ACCEPT (PRODUCTIVE CORECURSION).
--   slength : REJECT (NON-TERMINATING REFLECTION).
--
-- Productivity of a producer does not imply termination of
-- consumers traversing arbitrary codata.
--------------------------------------------------------------------------------

{-@ codata StreamWithEmpty a @-}
data StreamWithEmpty a
  = SEmpty
  | SConsE a (StreamWithEmpty a)

{-@ reflect slength @-}
slength :: StreamWithEmpty a -> Int
slength SEmpty       = 0
slength (SConsE _ xs) = 1 + slength xs

{-@ reflect ones @-}
ones :: StreamWithEmpty Int
ones = SConsE 1 ones


--------------------------------------------------------------------------------
-- 10. Mixed termination and productivity (FivesUp)
--
-- EXPECTED: ACCEPT (TERMINATION + PRODUCTIVITY).
--
-- Calls that skip values until the next multiple of five are
-- unguarded and decrease the metric
-- 4 - ((n - 1) mod 5).
--
-- Once a multiple of five is emitted under SCons, the recursive
-- call is guarded and checked for productivity.
--
-- This demonstrates that termination and productivity obligations
-- are checked independently at their respective recursive calls.
--------------------------------------------------------------------------------

{-@ reflect fivesUp @-}
{-@ fivesUp :: n:{Int | n >= 1} -> Stream Int
             / [4 - ((n - 1) mod 5)]
  @-}
fivesUp :: Int -> Stream Int
fivesUp n
  | n `mod` 5 == 0 = SCons n (fivesUp (n + 1))
  | otherwise      = fivesUp (n + 1)

--------------------------------------------------------------------------------
-- 11. Minimal end-to-end coinductive proof (upPos)
--
-- EXPECTED:
-- up : ACCEPT (PRODUCTIVE CORECURSION).
-- allPos : ACCEPT (POSITIVE COPREDICATE).
-- upPos : ACCEPT (COINDUCTIVE PROOF).
--
-- This is a minimal example exercising all three proposed annotations.
-- up is constructor-guarded, allPos has a positive recursive occurrence,
-- and upPos establishes the copredicate through finite-prefix induction.
--------------------------------------------------------------------------------

{-@ reflect up @-}
up :: Int -> Stream Int
up n = SCons n (up (n + 1))

{-@ copredicate allPos @-}
allPos :: Stream Int -> Bool
allPos (SCons x xs) = x > 0 && allPos xs

{-@ colemma upPos
    :: n:{Int | n > 0}
    -> {allPos (up n)}
  @-}
upPos :: Int -> Proof
upPos n = upPos (n + 1)


--------------------------------------------------------------------------------
-- 12. Mixed recursion with a non-terminating unguarded path
--
-- EXPECTED: REJECT (TERMINATION + PRODUCTIVITY ERRORS).
--
-- The True branch is productive: its recursive call is guarded by SCons.
-- The False branch recursively calls badMixed without producing a constructor
-- and without decreasing any termination metric.
--
-- Accepting the productive branch must not disable ordinary termination
-- checking for the unguarded recursive path.
--------------------------------------------------------------------------------

{-@ reflect badMixed @-}
badMixed :: Bool -> Stream Int
badMixed True  = SCons 1 (badMixed True)
badMixed False = badMixed False


--------------------------------------------------------------------------------
-- 13. Bounded consumer of codata (takeS)
--
-- EXPECTED: ACCEPT (TERMINATING CODATA CONSUMER).
--
-- Unlike slength, takeS consumes only a finite prefix of the stream.
-- Its recursive calls decrease the finite argument n, independently
-- of the structure of the codata input.
--
-- This demonstrates that codata consumers are permitted when their
-- termination can be established independently.
--------------------------------------------------------------------------------

{-@ reflect takeS @-}
{-@ takeS
    :: n:{Int | n >= 0}
    -> Stream a
    -> [a]
    / [n]
  @-}
takeS :: Int -> Stream a -> [a]
takeS n _ | n <= 0 = []
takeS n (SCons x xs) = x : takeS (n - 1) xs


--------------------------------------------------------------------------------
-- 14. Compositional positivity in copredicates
--
-- EXPECTED:
-- doubleNeg          : ACCEPT (POSITIVE RECURSIVE OCCURRENCE).
-- implicationPositive: ACCEPT (POSITIVE RECURSIVE OCCURRENCE).
-- implicationNegative: REJECT (NON-MONOTONE COPREDICATE).
--
-- Double negation preserves positive polarity.
--
-- Boolean implication is represented as `not p || q`:
--   * The antecedent p is negative.
--   * The consequent q is positive.
--
-- Positivity checking must compose polarity through nested logical
-- expressions rather than merely rejecting direct occurrences under
-- Boolean negation.
--------------------------------------------------------------------------------

{-@ copredicate doubleNeg @-}
doubleNeg :: Stream a -> Bool
doubleNeg (SCons _ xs) =
    not (not (doubleNeg xs))


-- A recursive occurrence in the consequent of an implication is positive.
-- Here, (x > 0) => implicationPositive xs is represented as:
-- not (x > 0) || implicationPositive xs.

{-@ copredicate implicationPositive @-}
implicationPositive :: Stream Int -> Bool
implicationPositive (SCons x xs) =
    (x <= 0) || implicationPositive xs


-- A recursive occurrence in the antecedent of an implication is negative.
-- Here, implicationNegative xs => (x > 0) is represented as:
-- not (implicationNegative xs) || (x > 0).

{-@ copredicate implicationNegative @-}
implicationNegative :: Stream Int -> Bool
implicationNegative (SCons x xs) = not (implicationNegative xs) || (x > 0)


--------------------------------------------------------------------------------
-- 15. Selective unfolding of corecursive generators
--
-- EXPECTED:
-- onesS     : ACCEPT (PRODUCTIVE CORECURSION).
-- onesHead  : ACCEPT (ONE-LAYER SELECTOR OBSERVATION).
-- onesTail  : ACCEPT (ONE-LAYER SELECTOR OBSERVATION).
--
-- Unrestricted unfolding of the recursive generator equation must not
-- be exposed to PLE.
--
-- Observations through selectors must nevertheless remain available:
--   sheadS onesS == 1
--   stailS onesS == onesS
--
-- These observations should be provable without unrestricted recursive
-- unfolding of onesS.
--------------------------------------------------------------------------------

{-@ reflect onesS @-}
onesS :: Stream Int
onesS = SCons 1 onesS

{-@ onesHead :: {sheadS onesS == 1} @-}
onesHead :: Proof
onesHead = ()

{-@ onesTail :: {stailS onesS == onesS} @-}
onesTail :: Proof
onesTail = ()


--------------------------------------------------------------------------------
-- SCOPE QUESTION: GADT / INDEXED CODATA
--
-- EqC1 above uses an indexed/GADT-style codata witness.
-- Whether this form of codata is supported in v1 remains an open
-- architectural question.
--
-- The first-order algebraic codata restriction does not, by itself,
-- establish whether refinement-indexed GADT codata is supported.
--------------------------------------------------------------------------------
