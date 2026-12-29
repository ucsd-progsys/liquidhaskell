{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443Opaque.hs:15:20" @-}

-- | Without @--typeclass@, opaque-reflecting a method would give @a@ and @b@
-- the same refinement, and @claim@ would be accepted even though it is
-- @False@ at runtime. It is rejected instead (#2443).
module T2443Opaque where

class C a where
  k :: Maybe a -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

{-@ opaque-reflect k @-}

{-@ a :: { v:Int | v == k Nothing } @-}
a :: Int
a = k (Nothing :: Maybe Int)

{-@ b :: { v:Int | v == k Nothing } @-}
b :: Int
b = k (Nothing :: Maybe Bool)

{-@ claim :: { v:Bool | v } @-}
claim :: Bool
claim = a == b
