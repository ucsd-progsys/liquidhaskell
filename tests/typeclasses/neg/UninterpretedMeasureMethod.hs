{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--expect-error-containing=is not a subtype of the required type" @-}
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

{-@ fitsInShort :: x:a -> {b:Buf | size x <= blen b + 1} -> () @-}
fitsInShort :: Sized a => a -> Buf -> ()
fitsInShort x b = fitsIn x b
