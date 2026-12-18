{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}

-- | Definitions used in T2832 through the module T2832LibB, which reexports
-- them (#2832).
module T2832LibA where

{-@ reflect incr @-}
incr :: Int -> Int
incr x = x + 1

class HasInt a where
  {-@ int :: a -> Int @-}
  int :: a -> Int
  other :: a -> Bool

instance HasInt Bool where
  int _ = 0
  other _ = True
