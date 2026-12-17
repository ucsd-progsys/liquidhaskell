{-@ LIQUID "--expect-error-containing=T2744.hs:23:1" @-}
{-@ LIQUID "--expect-error-containing=T2744.hs:27:1" @-}
{-@ LIQUID "--expect-error-containing=T2744.hs:37:1" @-}
{-@ LIQUID "--expect-error-containing=T2744.hs:42:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The methods of classes without specifications are lifted with the
-- definitions of their instances, so wrong specifications are rejected (#2744).
module T2744 where

import T2744Lib

class HasSize a where
  size :: a -> Int

instance HasSize Bool where
  size _ = 1

{-@ two :: {v:Int | v == size True} @-}
two :: Int
two = 2

{-@ notSize :: HasSize a => x:a -> {v:Int | v == size x} @-}
notSize :: HasSize a => a -> Int
notSize x = size x + 1

class Describe a where
  describe :: a -> Int
  describe _ = 7

instance Describe Bool

{-@ eight :: {v:Int | v == describe True} @-}
eight :: Int
eight = 8

-- A class without specifications defined in another module.
{-@ wrongInt :: {v:Int | v == int True} @-}
wrongInt :: Int
wrongInt = 1
