-- | Three functions in a where clause call each other. Only 'moreBytes' has a
-- GHC type signature. The other two, 'go' and 'twoBytes', are polymorphic in
-- their first parameter, which they pass along and never use.
--
-- GHC infers the types of 'go' and 'twoBytes' together and, as there is a
-- type variable to generalise, desugars them to a tuple
--
-- > ds = \@t -> letrec { go0 = ...; twoBytes0 = ... } in (go0, twoBytes0)
-- > go = \@t -> case ds @t of (x, _) -> x
-- > twoBytes = \@t -> case ds @t of (_, y) -> y
--
-- where @go0@ and @twoBytes0@ stand for the functions that the source
-- defines. In Core they are named @go@ and @twoBytes@, like the selectors,
-- and differ from them in their uniques.
--
-- This used to panic with "Termination expressions must be provided for all
-- mutually recursive binders".
module PartialSigs1Of3PolyWhere (validate) where

validate :: [Int] -> Maybe Int
validate = go () 0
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
