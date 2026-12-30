{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443Inline.hs:14:12" @-}

-- | Without @--typeclass@, inlines cannot use dictionaries, like reflected
-- functions (#2443).
module T2443Inline where

class C a where
  k :: Maybe a -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

{-@ inline i @-}
i :: Int
i = k (Nothing :: Maybe Int)
