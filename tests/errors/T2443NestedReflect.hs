{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443NestedReflect.hs:19:13" @-}
{-# LANGUAGE AllowAmbiguousTypes, NoDeepSubsumption, RankNTypes, TypeAbstractions, TypeApplications #-}

-- | Without @--typeclass@, reflecting @n@ is rejected since @n = m@ passes a
-- dictionary to @m@, even though GHC passes it without a lambda, and it comes
-- after another argument. Otherwise @claim@ would be accepted even though it
-- is @False@ at runtime (#2443).
module T2443NestedReflect where

class C a where
  k :: Int -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

m, n :: Int -> forall a. C a => Int -> Int
m _ @a = k @a
{-@ reflect n @-}
n = m

{-@ claim :: { v:Bool | v } @-}
claim :: Bool
claim = n 0 @Int 0 == n 0 @Bool 0
