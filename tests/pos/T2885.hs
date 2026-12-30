{-@ LIQUID "--higherorder" @-}

-- | Ignored binders can be used with @--higherorder@ (#2885).
module T2885 where

{-@ ignore step @-}
step :: Int -> Int
step m = m

{-@ ignore apply @-}
apply :: (Int -> Int) -> Int -> Int
apply f x = f x

{-@ ignore constant @-}
constant :: Int
constant = 0

{-@ use :: Int -> [Int] -> {v:[Int] | len v > 1} @-}
use :: Int -> [Int] -> [Int]
use x ys = map step (apply step x : constant : ys)

-- The type of an ignored function can be assumed explicitly.
{-@ ignore positive @-}
{-@ assume positive :: Int -> {v:Int | v > 0} @-}
positive :: Int -> Int
positive x = x

{-@ usePositive :: Int -> {v:Int | v > 0} @-}
usePositive :: Int -> Int
usePositive x = positive x
