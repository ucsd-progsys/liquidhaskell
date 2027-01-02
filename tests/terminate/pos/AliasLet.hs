-- | The same as tests/terminate/pos/AliasWhere.hs with the two functions in a
-- let expression. This used to panic with "Prelude.!!: index too large".
module AliasLet (count) where

count :: [Int] -> Bool
count ys =
  let go :: [Int] -> Bool
      go xs = case xs of
        [] -> True
        (_ : xs') -> more xs'

      more :: [Int] -> Bool
      more = go
   in more ys
