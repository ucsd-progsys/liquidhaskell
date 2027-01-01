-- | The same as tests/terminate/pos/PartialSigs1Of3PolyWhere.hs, except that
-- 'validate' calls 'twoBytes' as well as 'go'. Both are selectors of the
-- tuple, and the code outside the group refers to the two selectors and not
-- to the tuple. This used to panic with "Termination expressions must be
-- provided for all mutually recursive binders".
module PartialSigs1Of3PolyWhereBothUsed (validate) where

validate :: [Int] -> Maybe Int
validate ys = case go () 0 ys of
  Nothing -> twoBytes () 0 0 ys
  r -> r
  where
    {-@ go :: u -> Int -> xs:[Int] -> Maybe Int / [len xs, 0] @-}
    go u off xs = case xs of
      [] -> Nothing
      (c : xs')
        | c <= 0x7F -> go u (off + 1) xs'
        | c <= 0xBF -> Just off
        | c <= 0xDF -> twoBytes u off c xs'
        | otherwise -> moreBytes off 3 xs'

    {-@ twoBytes :: u -> Int -> Int -> xs:[Int] -> Maybe Int / [len xs, 0] @-}
    twoBytes u off c0 xs = case xs of
      [] -> Just off
      (c1 : xs')
        | c0 < c1 -> go u (off + 2) xs'
        | otherwise -> Just off

    {-@ moreBytes :: Int -> n:{Int | 1 <= n} -> xs:[Int] -> Maybe Int / [len xs, n] @-}
    moreBytes :: Int -> Int -> [Int] -> Maybe Int
    moreBytes off 1 xs = go () (off + 1) xs
    moreBytes off n xs = case xs of
      (_ : xs') -> moreBytes (off + 1) (n - 1) xs'
      _ -> Just off
