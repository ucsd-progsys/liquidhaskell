{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Classes are lifted to the logic even when none of their methods has a
-- specification (#2744).
module T2744 where

import T2744Lib

-- The example from the issue, with a class of this module.
class HasSize a where
  size :: a -> Int

instance HasSize Bool where
  size _ = 1

{-@ test :: HasSize a => x:a -> {v:Int | v == size x} @-}
test :: HasSize a => a -> Int
test x = size x

-- The instance method is reflected.
{-@ one :: {v:Int | v == size True} @-}
one :: Int
one = 1

-- A superclass without specifications, used in a method of a subclass.
class HasSize a => Grow a where
  {-@ grow :: x:a -> {v:a | size v >= size x} @-}
  grow :: a -> a

-- A class without specifications defined in another module.
{-@ fromLib :: HasInt a => x:a -> {v:Int | v == int x} @-}
fromLib :: HasInt a => a -> Int
fromLib x = int x

{-@ zero :: {v:Int | v == int True} @-}
zero :: Int
zero = 0

-- A class with a default method. The instance for Bool uses the default and
-- the instance for Int overrides it.
class Describe a where
  describe :: a -> Int
  describe _ = 7
  other :: a -> Int

instance Describe Bool where
  other _ = 1

instance Describe Int where
  describe _ = 3
  other _ = 2

{-@ seven :: {v:Int | v == describe True} @-}
seven :: Int
seven = 7

{-@ three :: x:Int -> {v:Int | v == describe x} @-}
three :: Int -> Int
three _ = 3
