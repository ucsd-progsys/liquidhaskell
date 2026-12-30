{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | The literals of a reflected function on Word have the same value in the logic.
module WordLit where

{-@ reflect next @-}
next :: Word -> Word
next x = x + 1

{-@ three :: {next 2 == 3} @-}
three :: ()
three = ()
