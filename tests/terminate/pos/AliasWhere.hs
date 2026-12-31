-- | Two functions in a where clause call each other. One of them, 'more', is
-- written as another name for 'go', so its right hand side has no lambda.
-- Nothing outside the where clause calls 'go', and the two are checked as the
-- one function they are.
--
-- This used to panic with "Prelude.!!: index too large".
module AliasWhere (count) where

count :: [Int] -> Bool
count ys = more ys
  where
    go :: [Int] -> Bool
    go xs = case xs of
      [] -> True
      (_ : xs') -> more xs'

    more :: [Int] -> Bool
    more = go
