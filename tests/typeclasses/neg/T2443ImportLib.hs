{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}

-- | Reflected functions that pass different dictionaries, imported by
-- T2443Import (#2443).
module T2443ImportLib where

class HasInt a where
  int :: Maybe a -> Int

instance HasInt Int  where int _ = 0
instance HasInt Bool where int _ = 1

{-@ reflect g1 @-}
g1 :: Int
g1 = int (Nothing :: Maybe Int)

{-@ reflect g2 @-}
g2 :: Int
g2 = int (Nothing :: Maybe Bool)
