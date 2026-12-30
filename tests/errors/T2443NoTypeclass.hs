{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443NoTypeclass.hs:17:13" @-}
{-@ LIQUID "--reflection" @-}

-- | Without @--typeclass@, reflecting functions that use dictionaries is
-- rejected. The branches of @r@ only differ in the dictionaries, so @claim@
-- would be accepted without them, even though it is @False@ at runtime
-- (#2443).
module T2443NoTypeclass where

class C a where
  k :: Maybe a -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

{-@ reflect r @-}
r :: Bool -> Int
r b = if b then k (Nothing :: Maybe Int) else k (Nothing :: Maybe Bool)

{-@ claim :: { v : Bool | v } @-}
claim :: Bool
claim = r True == r False
