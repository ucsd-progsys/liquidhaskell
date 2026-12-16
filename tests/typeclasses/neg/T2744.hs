{-@ LIQUID "--expect-error-containing=T2744.hs:20:1" @-}
{-@ LIQUID "--expect-error-containing=T2744.hs:24:1" @-}
{-@ LIQUID "--expect-error-containing=T2744.hs:34:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The methods of classes without specifications are lifted with the
-- definitions of their instances, so wrong specifications are rejected (#2744).
module T2744 where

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
