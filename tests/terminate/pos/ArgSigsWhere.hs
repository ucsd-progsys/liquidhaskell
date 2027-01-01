{-# LANGUAGE ScopedTypeVariables #-}
-- | Two functions in a where clause call each other. 'more' has a type
-- signature. 'go' has none, and each of its arguments has a type annotation
-- instead. Those annotations are not a type signature for 'go'. GHC still
-- infers the type of 'go', so 'go' desugars to the same wrapper as in
-- tests/terminate/pos/PartialSigs1Of2Where.hs.
--
-- This used to panic with "makeTermEnvs: no terminating expression for go".
module ArgSigsWhere (count) where

count :: [Int] -> Bool
count = go 0
  where
    {-@ go :: Int -> xs:[Int] -> Bool / [len xs, 0] @-}
    go (off :: Int) (xs :: [Int]) = case xs of
      [] -> True
      (c : xs')
        | c <= 0x7F -> go (off + 1) xs'
        | otherwise -> more off xs'

    {-@ more :: Int -> xs:[Int] -> Bool / [len xs, 1] @-}
    more :: Int -> [Int] -> Bool
    more off xs = go (off + 1) xs
