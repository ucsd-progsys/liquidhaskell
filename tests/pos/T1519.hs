{-# LANGUAGE TypeFamilies #-}
-- | Refinements on data families are propagated (#1519).
module T1519 where

data family Vec a
newtype instance Vec Int = VecInt [Int]

{-@ measure held :: Vec a -> Int @-}

{-@ assume size :: v:Vec Int -> {n:Int | n == held v} @-}
size :: Vec Int -> Int
size (VecInt xs) = length xs

{-@ same :: v:Vec Int -> {w:Vec Int | held w == held v} @-}
same :: Vec Int -> Vec Int
same v = v

{-@ sizeOfSame :: v:Vec Int -> {n:Int | n == held v} @-}
sizeOfSame :: Vec Int -> Int
sizeOfSame v = size (same v)
