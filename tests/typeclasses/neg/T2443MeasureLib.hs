{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-# LANGUAGE AllowAmbiguousTypes, ScopedTypeVariables, TypeApplications #-}

-- | A reflected function with a class constraint, imported by T2443Measure
-- (#2443).
module T2443MeasureLib where

class C a where
  k :: Int -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

{-@ reflect f @-}
f :: forall a. C a => Int -> Int
f x = k @a x
