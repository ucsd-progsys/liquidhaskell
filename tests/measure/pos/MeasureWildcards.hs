-- | Two wildcards in a measure equation are two fields, not one field twice.
module MeasureWildcards where

data P = P { fa :: Int, fb :: Bool, fc :: Int }

{-@ data P = P { fa :: Int, fb :: Bool, fc :: Int } @-}

{-@ measure third :: P -> Int
      third (P _ _ z) = z
@-}

{-@ right :: {p:P | fa p == 1 && fb p && third p == 3} @-}
right :: P
right = P 1 True 3
