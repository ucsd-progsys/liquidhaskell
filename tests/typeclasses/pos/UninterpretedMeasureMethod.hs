{-@ LIQUID "--typeclass" @-}
-- | The specification of a class method can use a measure that has no Haskell
-- definition (#2791).
module UninterpretedMeasureMethod where

data Buf = Buf

{-@ measure blen :: Buf -> Int @-}

class Sized a where
  {-@ size :: a -> Nat @-}
  size :: a -> Int
  {-@ fitsIn :: x:a -> {b:Buf | size x <= blen b} -> () @-}
  fitsIn :: a -> Buf -> ()

{-@ fitsInWithRoom :: x:a -> {b:Buf | size x + 1 <= blen b} -> () @-}
fitsInWithRoom :: Sized a => a -> Buf -> ()
fitsInWithRoom x b = fitsIn x b
