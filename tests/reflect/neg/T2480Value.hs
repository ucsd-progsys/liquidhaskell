{-@ LIQUID "--expect-error-containing=Cannot make Logical Substitution of Recursive Definitions" @-}
{-@ LIQUID "--reflection" @-}

-- | Local recursive values are not lifted, since their equations would not
-- terminate (#2480).
module T2480Value where

{-@ reflect firstOnes @-}
firstOnes :: Int -> Int
firstOnes n = case ones of
                (x:_) -> x + n
  where
    ones = 1 : ones
