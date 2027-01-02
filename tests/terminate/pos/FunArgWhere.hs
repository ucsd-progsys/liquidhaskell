-- | Two functions in a where clause call each other. 'more' has a type
-- signature and 'go' has none, as in
-- tests/terminate/pos/PartialSigs1Of2Where.hs. The first argument of each is
-- itself a function.
--
-- This used to panic with "makeTermEnvs: no terminating expression for go".
module FunArgWhere (count) where

count :: [Int] -> Bool
count = go (<= 0x7F) 0
  where
    {-@ go :: (Int -> Bool) -> Int -> xs:[Int] -> Bool / [len xs, 0] @-}
    go p off xs = case xs of
      [] -> True
      (c : xs')
        | p c -> go p (off + 1) xs'
        | otherwise -> more p off xs'

    {-@ more :: (Int -> Bool) -> Int -> xs:[Int] -> Bool / [len xs, 1] @-}
    more :: (Int -> Bool) -> Int -> [Int] -> Bool
    more p off xs = go p (off + 1) xs
