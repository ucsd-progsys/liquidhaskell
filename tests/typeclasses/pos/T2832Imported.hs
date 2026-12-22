{-@ LIQUID "--typeclass" @-}

-- | Methods of imported classes can be used in specifications, also when the
-- class comes from a module that is not checked with @--typeclass@ (#2832).
module T2832Imported where

import T2832NoTcLib

{-@ describe :: Show a => x:a -> {v:String | v == show x} @-}
describe :: Show a => a -> String
describe x = show x

{-@ combine :: Monoid a => x:a -> y:a -> {v:a | v == mappend x y} @-}
combine :: Monoid a => a -> a -> a
combine x y = mappend x y

{-@ sizeOf :: HasSize a => x:a -> {v:Int | v == size x} @-}
sizeOf :: HasSize a => a -> Int
sizeOf x = size x
