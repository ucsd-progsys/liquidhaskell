-- | Like tests/terminate/pos/PartialSigs1Of2Where.hs, but with two bindings
-- without a type signature and one with a type signature in the group. The
-- shape of validateUTF8 in Cabal-syntax's Distribution.Utils.Generic.
--
-- This used to panic with "makeTermEnvs: no terminating expression for go".
module PartialSigs1Of3Where (validate) where

validate :: [Int] -> Maybe Int
validate = go 0
  where
    {-@ go :: Int -> xs:[Int] -> Maybe Int / [len xs, 0] @-}
    go off xs = case xs of
      [] -> Nothing
      (c : xs')
        | c <= 0x7F -> go (off + 1) xs'
        | c <= 0xBF -> Just off
        | c <= 0xDF -> twoBytes off c xs'
        | otherwise -> moreBytes off 3 xs'

    {-@ twoBytes :: Int -> Int -> xs:[Int] -> Maybe Int / [len xs, 0] @-}
    twoBytes off c0 xs = case xs of
      [] -> Just off
      (c1 : xs')
        | c0 < c1 -> go (off + 2) xs'
        | otherwise -> Just off

    {-@ moreBytes :: Int -> n:{Int | 1 <= n} -> xs:[Int] -> Maybe Int / [len xs, n] @-}
    moreBytes :: Int -> Int -> [Int] -> Maybe Int
    moreBytes off 1 xs = go (off + 1) xs
    moreBytes off n xs = case xs of
      (_ : xs') -> moreBytes (off + 1) (n - 1) xs'
      _ -> Just off
