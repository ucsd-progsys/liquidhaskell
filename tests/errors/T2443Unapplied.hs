{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443Unapplied.hs:20:13" @-}
{-# LANGUAGE AllowAmbiguousTypes, RankNTypes, TypeAbstractions, TypeApplications #-}

-- | Without @--typeclass@, reflecting @r@ is rejected since it mentions @k@
-- without its dictionary. Reflecting @r@ would make LH opaque-reflect @k@, and
-- @claim@ would be accepted even though it is @False@ at runtime (#2443).
module T2443Unapplied where

class C a where
  k :: Int -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

{-@ reflect app @-}
app :: (forall a. C a => Int -> Int) -> Int
app _ = 0

{-@ reflect r @-}
r :: Int
r = app (\ @a -> k @a)

{-@ claim :: { v:Bool | v } @-}
claim :: Bool
claim = k @Int 0 == k @Bool 0
