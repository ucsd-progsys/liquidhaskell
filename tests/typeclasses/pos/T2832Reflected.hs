{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Methods of imported classes can be used in the bodies of reflected
-- functions, together with specifications that use the methods (#2832).
module T2832Reflected where

import T2832NoTcLib

{-@ reflect twiceSize @-}
twiceSize :: HasSize a => a -> Int
twiceSize x = size x + size x

{-@ unfoldSize :: HasSize a => x:a -> {v:Int | v == size x + size x} @-}
unfoldSize :: HasSize a => a -> Int
unfoldSize x = twiceSize x

{-@ reflect both @-}
both :: Monoid a => a -> a
both x = mappend x x

{-@ unfoldBoth :: Monoid a => x:a -> {v:a | v == mappend x x} @-}
unfoldBoth :: Monoid a => a -> a
unfoldBoth x = both x
