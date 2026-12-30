{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
module WordLit where

{-@ reflect next @-}
next :: Word -> Word
next x = x + 1

{-@ four :: {next 2 == 4} @-}
four :: ()
four = ()
