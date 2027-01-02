-- | Two functions in a where clause calling each other, with a GHC type
-- signature on only one of them. GHC typechecks 'go', which has no type
-- signature, on its own, so it desugars to
--
-- > go = letrec go0 = \off xs -> ... in go0
--
-- inside the letrec that also binds 'more'. Here @go0@ stands for the inner
-- binder. In Core both binders are named @go@ and differ in their uniques.
--
-- This used to panic with "makeTermEnvs: no terminating expression for go".
module PartialSigs1Of2Where (count) where

count :: [Int] -> Bool
count = go 0
  where
    {-@ go :: Int -> xs:[Int] -> Bool / [len xs, 0] @-}
    go off xs = case xs of
      [] -> True
      (c : xs')
        | c <= 0x7F -> go (off + 1) xs'
        | otherwise -> more off xs'

    {-@ more :: Int -> xs:[Int] -> Bool / [len xs, 1] @-}
    more :: Int -> [Int] -> Bool
    more off xs = go (off + 1) xs
