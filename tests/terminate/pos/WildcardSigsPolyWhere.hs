{-# LANGUAGE PartialTypeSignatures #-}
{-# OPTIONS_GHC -Wno-partial-type-signatures #-}
-- | Three functions in a where clause call each other. The signature of
-- 'moreBytes' is complete. The signatures of 'go' and 'twoBytes' each have a
-- wildcard, and both functions are polymorphic in their first parameter.
--
-- GHC desugars 'go' and 'twoBytes' to a tuple, as in
-- tests/terminate/pos/PartialSigs1Of3PolyWhere.hs. Only 'go' is called from
-- outside the two, so there is one selector, and GHC inlines the tuple into it
--
-- > go = \@u ->
-- >   case letrec { go0 = ...; twoBytes0 = ... } in (go0, twoBytes0) of
-- >     (x, _) -> x
--
-- where @go0@ and @twoBytes0@ stand for the functions that the source
-- defines.
--
-- This used to panic with "Termination expressions must be provided for all
-- mutually recursive binders".
module WildcardSigsPolyWhere (validate) where

validate :: [Int] -> Maybe Int
validate = go () 0
  where
    {-@ go :: u -> Int -> xs:[Int] -> Maybe Int / [len xs, 0] @-}
    go :: _ -> Int -> [Int] -> Maybe Int
    go u off xs = case xs of
      [] -> Nothing
      (c : xs')
        | c <= 0x7F -> go u (off + 1) xs'
        | otherwise -> twoBytes u off c xs'

    {-@ twoBytes :: u -> Int -> Int -> xs:[Int] -> Maybe Int / [len xs, 0] @-}
    twoBytes :: u -> Int -> Int -> _
    twoBytes u off c0 xs = case xs of
      [] -> Just off
      (c1 : xs')
        | c0 < c1 -> go u (off + 2) xs'
        | otherwise -> moreBytes off xs'

    {-@ moreBytes :: Int -> xs:[Int] -> Maybe Int / [len xs, 1] @-}
    moreBytes :: Int -> [Int] -> Maybe Int
    moreBytes off xs = go () (off + 1) xs
