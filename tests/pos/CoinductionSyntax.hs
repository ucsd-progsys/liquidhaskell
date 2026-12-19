module CoinductionSyntax where

-- PR 1 regression fixture: exercise coinductive annotation plumbing.
-- No coinductive verification semantics are expected yet.

{-@ codata Stream a @-}
data Stream a = SEmpty | SCons a (Stream a)

-- A non-recursive copredicate keeps this fixture compatible
-- with the existing termination and reflection machinery.
{-@ copredicate allPos @-}
{-@ reflect allPos @-}
allPos :: Stream Int -> Bool
allPos _ = True

type Proof = ()

-- The colemma has a trivial, terminating implementation.
-- Its signature exercises ordinary refinement-signature plumbing.
{-@ colemma allPosHolds :: s:Stream Int -> {true} @-}
allPosHolds :: Stream Int -> Proof
allPosHolds _ = ()
