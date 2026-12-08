{-# LANGUAGE FlexibleContexts, UndecidableInstances #-}
{-@ LIQUID "--expect-error-containing=Could not deduce" @-}
{-@ LIQUID "--expect-error-containing=MissingInstanceInSpec.hs:18:14" @-}
{-@ LIQUID "--typeclass" @-}
module MissingInstanceInSpec where

class C a where
  {-@ f :: a -> Int @-}
  f :: a -> Int

data T = T

-- The instance needs C T, which does not exist
instance C T => C Int where
  f _ = 0

class HasNat a where
  {-@ nat :: x:a -> {v:Nat | f v == 0} @-}
  nat :: a -> Int

instance HasNat Bool where
  nat _ = 0
