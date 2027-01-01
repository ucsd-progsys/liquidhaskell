{-# LANGUAGE ViewPatterns #-}
-- | Two functions in a where clause call each other. 'more' has a type
-- signature and 'go' has none, as in
-- tests/terminate/pos/PartialSigs1Of2Where.hs. The second argument of 'go' is
-- a view pattern that refers to the first argument. GHC keeps a lambda for
-- each argument and applies the view inside them
--
-- > go = letrec go0 = \lim ds xs -> let lo = min lim ds in ... in go0
--
-- so 'go' still has three parameters for the termination check.
--
-- This used to panic with "makeTermEnvs: no terminating expression for go".
module ViewPatternWhere (count) where

count :: [Int] -> Bool
count = go 0 0
  where
    {-@ go :: Int -> Int -> xs:[Int] -> Bool / [len xs, 0] @-}
    go lim (min lim -> lo) xs = case xs of
      [] -> lo <= lim
      (c : xs')
        | c <= lo -> go c lim xs'
        | otherwise -> more lim xs'

    {-@ more :: Int -> xs:[Int] -> Bool / [len xs, 1] @-}
    more :: Int -> [Int] -> Bool
    more lim xs = go (lim + 1) lim xs
