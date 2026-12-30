{-@ LIQUID "--expect-error-containing=T2885.hs:13:1" @-}
{-@ LIQUID "--reflection" @-}

-- | Calling an ignored function gives a type error, and not a crash (#2885).
module T2885 where

{-@ ignore step @-}
step :: Int -> Int
step m = m

{-@ use :: Int -> {v:Int | v > 0} @-}
use :: Int -> Int
use x = step x
