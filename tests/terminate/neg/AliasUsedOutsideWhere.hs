{-@ LIQUID "--expect-error-containing=No decreasing 0-th argument on more" @-}
-- | The same as tests/terminate/pos/AliasWhere.hs, except that 'count' calls
-- 'go' as well as 'more'. Then 'go' and 'more' stay two functions, and 'more'
-- has no parameter to decrease on. This must be reported as a termination
-- error.
module AliasUsedOutsideWhere (count) where

count :: [Int] -> Bool
count ys = go ys && more ys
  where
    go :: [Int] -> Bool
    go xs = case xs of
      [] -> True
      (_ : xs') -> more xs'

    more :: [Int] -> Bool
    more = go
