{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | Two wildcards in a measure equation are two fields, not one field twice.
module MeasureWildcards where

data P = P { fa :: Int, fb :: Int, fc :: Int }

{-@ data P = P { fa :: Int, fb :: Int, fc :: Int } @-}

{-@ measure third :: P -> Int
      third (P _ _ z) = z
@-}

{-@ wrong :: {p:P | fa p == 2} @-}
wrong :: P
wrong = P 1 2 3
