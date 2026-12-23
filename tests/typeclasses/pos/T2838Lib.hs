{-@ LIQUID "--typeclass" @-}

-- | A module where a class is lifted, imported by T2838 (#2838).
module T2838Lib where

class HasInt a where
  {-@ int :: a -> Int @-}
  int :: a -> Int

instance HasInt Bool where
  int _ = 0
