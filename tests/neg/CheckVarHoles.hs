{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--check-var=dec" @-}
-- | The callers of a function are needed to fill the holes of its signature: this
-- module would be accepted if `misuse` was left out.
module CheckVarHoles (other) where

{-@ dec :: x:_ -> {v:Int | v >= 0} @-}
dec :: Int -> Int
dec x = x

misuse :: Int
misuse = dec (-5)

other :: Int
other = 3
