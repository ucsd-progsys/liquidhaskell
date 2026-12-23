{-@ LIQUID "--expect-error-containing=T2832Reflected.hs:18:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A wrong claim about a reflected function that uses a method of an
-- imported class is rejected (#2832).
module T2832Reflected where

import T2832NoTcLib

{-@ reflect twiceSize @-}
twiceSize :: HasSize a => a -> Int
twiceSize x = size x + size x

{-@ unfoldSize :: HasSize a => x:a -> {v:Int | v == size x + size x + 1} @-}
unfoldSize :: HasSize a => a -> Int
unfoldSize x = twiceSize x
