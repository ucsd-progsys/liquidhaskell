{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | The same as tests/terminate/pos/PartialSigs1Of3PolyWhere.hs without
-- termination metrics. The default metric is @off@, the first argument after
-- the polymorphic one, and no call passes a smaller @off@. The termination
-- check must report that as a type mismatch on each of those calls. This
-- checks that the group is still rejected once the tuple has been removed.
module PartialSigs1Of3PolyWhere (validate) where

validate :: [Int] -> Maybe Int
validate = go () 0
  where
    go u off xs = case xs of
      [] -> Nothing
      (c : xs')
        | c <= 0x7F -> go u (off + 1) xs'
        | c <= 0xBF -> Just off
        | c <= 0xDF -> twoBytes u off c xs'
        | otherwise -> moreBytes off 3 xs'

    twoBytes u off c0 xs = case xs of
      [] -> Just off
      (c1 : xs')
        | c0 < c1 -> go u (off + 2) xs'
        | otherwise -> Just off

    moreBytes :: Int -> Int -> [Int] -> Maybe Int
    moreBytes off 1 xs = go () (off + 1) xs
    moreBytes off n xs = case xs of
      (_ : xs') -> moreBytes (off + 1) (n - 1) xs'
      _ -> Just off
