{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443Nested.hs:20:20" @-}
{-# LANGUAGE AllowAmbiguousTypes, RankNTypes, TypeAbstractions, TypeApplications #-}

-- | Without @--typeclass@, functions cannot be opaque-reflected if they have a
-- class constraint in any part of their types, not only at the beginning.
-- Otherwise the two calls in @claim@ would be the same term in the logic, and
-- @claim@ would be accepted even though it is @False@ at runtime (#2443).
module T2443Nested where

class C a where
  k :: Int -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

n :: Int -> forall a. C a => Int -> Int
n _ @a = k @a

{-@ opaque-reflect n @-}

{-@ claim :: { v:Bool | v } @-}
claim :: Bool
claim = n 0 @Int 0 == n 0 @Bool 0
