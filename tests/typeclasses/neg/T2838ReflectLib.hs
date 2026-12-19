{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}

-- | Reflected functions that use the methods of a lifted class, imported by
-- T2838Reflect (#2838).
module T2838ReflectLib where

class HasInt a where
  int :: a -> Int

instance HasInt Bool where
  int _ = 0

{-@ reflect f @-}
f :: HasInt a => a -> Int
f x = int x + 1

{-@ reflect g @-}
g :: Bool -> Int
g b = int b + 1
