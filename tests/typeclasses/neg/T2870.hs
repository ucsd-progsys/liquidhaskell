{-@ LIQUID "--expect-error-containing=T2870.hs:15:1" @-}
{-@ LIQUID "--typeclass" @-}

-- | The signatures of inlines are elaborated without mixing up their
-- arguments, which are named @x##1@, @x##2@, ... (#2870).
module T2870 where

{-@ inline first @-}
first :: Int -> Int -> Int
first x _ = x

-- The error must be here, and not in the definition of 'first'.
{-@ two :: {v:Int | v == 2} @-}
two :: Int
two = first 1 2
