{-@ LIQUID "--expect-error-containing=which the logic drops without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443EtaReduced.hs:16:13" @-}
{-@ LIQUID "--reflection" @-}

-- | Without @--typeclass@, the logic drops the dictionary that @s@ passes to
-- @k@, so @s@ would have the same definition at every instance. GHC passes it
-- without a lambda, since @s = k@, and reflecting @s@ is rejected too (#2443).
module T2443EtaReduced where

class C a where
  k :: Maybe a -> Int

instance C Int  where k _ = 0
instance C Bool where k _ = 1

{-@ reflect s @-}
s :: C a => Maybe a -> Int
s = k
