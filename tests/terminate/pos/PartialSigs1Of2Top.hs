-- | The same as tests/terminate/pos/PartialSigs1Of2Where.hs with the two
-- functions at the top level. This used to panic with "Termination
-- expressions must be provided for all mutually recursive binders".
module PartialSigs1Of2Top (count) where

count :: [Int] -> Bool
count = go 0

{-@ go :: Int -> xs:[Int] -> Bool / [len xs, 0] @-}
go off xs = case xs of
  [] -> True
  (c : xs')
    | c <= 0x7F -> go (off + 1) xs'
    | otherwise -> more off xs'

{-@ more :: Int -> xs:[Int] -> Bool / [len xs, 1] @-}
more :: Int -> [Int] -> Bool
more off xs = go (off + 1) xs
