{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--expect-error-containing=is not a subtype of the required type" @-}
-- | A refinement can use a class method together with a measure that has no
-- Haskell definition (#2791).
module UninterpretedMeasure where

class Sized a where
  {-@ size :: a -> Nat @-}
  size :: a -> Int

data Buf = Buf

{-@ measure blen :: Buf -> Int @-}

{-@ fits :: x:a -> {b:Buf | size x <= blen b} -> () @-}
fits :: Sized a => a -> Buf -> ()
fits _ _ = ()

{-@ fitsShort :: x:a -> {b:Buf | size x <= blen b + 1} -> () @-}
fitsShort :: Sized a => a -> Buf -> ()
fitsShort x b = fits x b
