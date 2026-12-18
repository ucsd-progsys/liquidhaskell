{-@ LIQUID "--expect-error-containing=T2832Imported.hs:13:1" @-}
{-@ LIQUID "--expect-error-containing=T2832Imported.hs:17:1" @-}
{-@ LIQUID "--expect-error-containing=T2832Imported.hs:21:1" @-}
{-@ LIQUID "--typeclass" @-}

-- | Wrong claims about methods of imported classes are rejected (#2832).
module T2832Imported where

import T2832NoTcLib

{-@ describe :: Show a => x:a -> y:a -> {v:String | v == show y} @-}
describe :: Show a => a -> a -> String
describe x _ = show x

{-@ combine :: Monoid a => x:a -> y:a -> {v:a | v == mappend x y} @-}
combine :: Monoid a => a -> a -> a
combine x y = mappend y x

{-@ sizeOf :: HasSize a => x:a -> {v:Int | v == size x + 1} @-}
sizeOf :: HasSize a => a -> Int
sizeOf x = size x
