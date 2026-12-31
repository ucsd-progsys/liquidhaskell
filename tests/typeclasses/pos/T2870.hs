{-@ LIQUID "--typeclass" @-}

-- | The signatures of inlines are elaborated without mixing up their
-- arguments, which are named @x##1@, @x##2@, ... (#2870).
module T2870 where

import Prelude hiding (const)

{-@ inline const @-}
const :: a -> b -> a
const x _ = x

{-@ inline first @-}
first :: Int -> Int -> Int
first x _ = x

{-@ one :: {v:Int | v == 1} @-}
one :: Int
one = first 1 2

{-@ inline mid3 @-}
mid3 :: Int -> Int -> Int -> Int
mid3 _ y _ = y

{-@ two :: {v:Int | v == 2} @-}
two :: Int
two = mid3 1 2 3
