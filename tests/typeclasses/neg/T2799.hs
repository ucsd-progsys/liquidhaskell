{-# LANGUAGE FlexibleContexts, UndecidableInstances #-}
{-@ LIQUID "--expect-error-containing=T2799.hs:22:17" @-}
{-@ LIQUID "--typeclass" @-}
-- | A wrong specification that uses the methods of an instance with a
-- context is rejected (#2799).
module T2799 where

class C a where
  {-@ f :: x:a -> {v:Int | v == 0} @-}
  f :: a -> Int

data T = T

instance C T => C Int where
  f _ = 0

class C T => HasNat a where
  {-@ nat :: x:a -> {v:Nat | f v == 1} @-}
  nat :: a -> Int

instance C T => HasNat Bool where
  nat _ = const 0 (f (0 :: Int))
