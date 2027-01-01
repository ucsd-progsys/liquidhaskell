{-@ LIQUID "--expect-error-containing=No decreasing parameter" @-}
module CoDataNoSizeMetric where

{-@ codata Stream a @-}
data Stream a = SCons a (Stream a)

-- Under default configuration (no --nostruct), codata must not be treated as
-- an inductive structural termination argument or acquire an auto-generated
-- inductive size/decreasing metric.
{-@ sumStream :: Stream Int -> Int @-}
sumStream :: Stream Int -> Int
sumStream (SCons x xs) = x + sumStream xs
