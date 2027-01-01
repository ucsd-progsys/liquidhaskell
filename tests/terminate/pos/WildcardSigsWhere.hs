{-# LANGUAGE PartialTypeSignatures #-}
{-# OPTIONS_GHC -Wno-partial-type-signatures #-}
-- | Two functions in a where clause call each other. The signature of 'more'
-- is complete and the signature of 'go' has a wildcard. GHC infers the type
-- of a binding that has a partial signature, as it does for one without a
-- signature, so 'go' desugars to the same wrapper as in
-- tests/terminate/pos/PartialSigs1Of2Where.hs.
--
-- This used to panic with "makeTermEnvs: no terminating expression for go".
module WildcardSigsWhere (count) where

count :: [Int] -> Bool
count = go 0
  where
    {-@ go :: Int -> xs:[Int] -> Bool / [len xs, 0] @-}
    go :: _ -> [Int] -> Bool
    go off xs = case xs of
      [] -> True
      (c : xs')
        | c <= 0x7F -> go (off + 1) xs'
        | otherwise -> more off xs'

    {-@ more :: Int -> xs:[Int] -> Bool / [len xs, 1] @-}
    more :: Int -> [Int] -> Bool
    more off xs = go (off + 1) xs
