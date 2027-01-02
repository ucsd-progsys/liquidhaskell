-- | The same as tests/terminate/pos/PartialSigs1Of3Where.hs with the three
-- functions at the top level. Nothing but 'go' calls 'twoBytes', so its alias
-- is outside the recursive group. This used to panic with "Termination
-- expressions must be provided for all mutually recursive binders".
module PartialSigs1Of3Top (validate) where

validate :: [Int] -> Maybe Int
validate = go 0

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
