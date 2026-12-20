{-@ LIQUID "--expect-error-containing=No decreasing parameter" @-}
{-@ LIQUID "--reflection" @-}

-- | Local recursive values are lifted like local functions, and as at the
-- top level, the termination check rejects them (#2480).
module T2480Value where

{-@ reflect firstOnes @-}
firstOnes :: Int -> Int
firstOnes n = case ones of
                (x:_) -> x + n
                [] -> n
  where
    ones = 1 : ones
