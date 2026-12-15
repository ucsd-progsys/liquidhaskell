{-# LANGUAGE FlexibleContexts, UndecidableInstances #-}
{-@ LIQUID "--typeclass" @-}
-- | Specifications can use the methods of an instance with a context, like
-- @instance C T => C Int@, whose dictionary is built from another one
-- (#2799).
module T2799 where

class C a where
  {-@ f :: x:a -> {v:Int | v == 0} @-}
  f :: a -> Int

class D a where
  {-@ g :: x:a -> {v:Int | v == 1} @-}
  g :: a -> Int

data T = T
data U = U

instance C T => C Int where
  f _ = 0

class C T => HasNat a where
  {-@ nat :: x:a -> {v:Nat | f v == 0} @-}
  nat :: a -> Int

instance C T => HasNat Bool where
  nat _ = const 0 (f (0 :: Int))

-- An instance with more than one constraint in its context
instance (C T, D U) => C Bool where
  f _ = 0

class (C T, D U) => HasZero a where
  {-@ zero :: x:a -> {v:Bool | f v == 0} @-}
  zero :: a -> Bool

instance (C T, D U) => HasZero Int where
  zero _ = const True (f True)
