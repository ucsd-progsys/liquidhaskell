{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443EtaReduced.hs:16:13" @-}
{-@ LIQUID "--reflection" @-}

-- | Without @--typeclass@, reflecting @s@ is rejected since it passes a
-- dictionary to @k@, even though GHC passes it without a lambda because
-- @s = k@ (#2443).
module T2443EtaReduced where

class C a where
  k :: Maybe a -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

{-@ reflect s @-}
s :: C a => Maybe a -> Int
s = k
