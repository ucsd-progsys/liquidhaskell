-- | Three functions in a where clause call each other. Only 'more' has a GHC
-- type signature. GHC infers an @Ord@ constraint for the other two, 'go' and
-- 'skip', so the tuple that it desugars them to takes a dictionary as well as
-- a type
--
-- > ds = \@b $dOrd -> letrec { go0 = ...; skip0 = ... } in (go0, skip0)
-- > go = \@b $dOrd -> case ds @b $dOrd of (x, _) -> x
--
-- where @go0@ and @skip0@ stand for the functions that the source defines.
-- There is no selector for 'skip', as nothing but @go0@ calls it.
--
-- This used to panic with "Termination expressions must be provided for all
-- mutually recursive binders".
module PartialSigs1Of3ClassWhere (sorted) where

sorted :: [Int] -> Bool
sorted = go 0
  where
    {-@ go :: Ord a => a -> xs:[a] -> Bool / [len xs, 0] @-}
    go lo xs = case xs of
      [] -> True
      (c : xs')
        | lo <= c -> go c xs'
        | otherwise -> skip lo xs'

    {-@ skip :: Ord a => a -> xs:[a] -> Bool / [len xs, 0] @-}
    skip lo xs = case xs of
      [] -> False
      (c : xs')
        | c < lo -> go c xs'
        | otherwise -> more lo xs'

    {-@ more :: Ord b => b -> xs:[b] -> Bool / [len xs, 1] @-}
    more :: Ord b => b -> [b] -> Bool
    more lo xs = go lo xs
