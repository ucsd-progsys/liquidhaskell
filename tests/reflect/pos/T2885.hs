{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Ignored functions can be called with @--reflection@ (#2885).
module T2885 where

{-@ ignore step @-}
step :: Int -> Int
step m = m

{-@ ignore twice @-}
{-@ twice :: (a -> a) -> a -> a @-}
twice :: (a -> a) -> a -> a
twice f x = f (f x)

use :: Int -> Int
use x = step x

{-@ checked :: Int -> {v:Int | v >= 0} @-}
checked :: Int -> Int
checked x = let y = step x in if y >= 0 then y else 0

higherOrder :: Int -> [Int] -> [Int]
higherOrder x ys = map step (twice step x : ys)

-- An ignored function keeps the type of its reflection.
{-@ ignore next @-}
{-@ reflect next @-}
next :: Int -> Int
next x = x + 1

{-@ useNext :: x:Int -> {v:Int | v == x + 1} @-}
useNext :: Int -> Int
useNext x = next x
