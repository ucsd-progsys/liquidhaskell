-- | The same as tests/terminate/pos/PartialSigs1Of2Where.hs with the two
-- functions in a let expression. This used to panic with
-- "makeTermEnvs: no terminating expression for go".
module PartialSigs1Of2Let (count) where

count :: [Int] -> Bool
count =
  let {-@ go :: Int -> xs:[Int] -> Bool / [len xs, 0] @-}
      go off xs = case xs of
        [] -> True
        (c : xs')
          | c <= 0x7F -> go (off + 1) xs'
          | otherwise -> more off xs'

      {-@ more :: Int -> xs:[Int] -> Bool / [len xs, 1] @-}
      more :: Int -> [Int] -> Bool
      more off xs = go (off + 1) xs
   in go 0
