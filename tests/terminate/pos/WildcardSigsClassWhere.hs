{-# LANGUAGE PartialTypeSignatures #-}
{-# OPTIONS_GHC -Wno-partial-type-signatures #-}
-- | Two functions in a where clause call each other. The signature of 'more'
-- is complete. The signature of 'go' has a wildcard in place of its
-- constraints, and GHC infers @Ord a@ for it. Then 'go' desugars to a wrapper
-- that takes a dictionary
--
-- > go = \@a $dOrd -> letrec go0 = \lo xs -> ... in go0
--
-- where @go0@ stands for the function that the source defines.
--
-- This used to panic with "makeTermEnvs: no terminating expression for go".
module WildcardSigsClassWhere (sorted) where

sorted :: [Int] -> Bool
sorted = go 0
  where
    {-@ go :: Ord a => a -> xs:[a] -> Bool / [len xs, 0] @-}
    go :: _ => a -> [a] -> Bool
    go lo xs = case xs of
      [] -> True
      (c : xs')
        | lo <= c -> go c xs'
        | otherwise -> more lo xs'

    {-@ more :: Ord b => b -> xs:[b] -> Bool / [len xs, 1] @-}
    more :: Ord b => b -> [b] -> Bool
    more lo xs = go lo xs
