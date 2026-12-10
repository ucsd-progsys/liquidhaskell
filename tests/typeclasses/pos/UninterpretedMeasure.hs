{-@ LIQUID "--typeclass" @-}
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

{-@ fitsWithRoom :: x:a -> {b:Buf | size x + 1 <= blen b} -> () @-}
fitsWithRoom :: Sized a => a -> Buf -> ()
fitsWithRoom x b = fits x b

-- A polymorphic measure.
data Box b = Box b

{-@ measure bcap :: Box b -> Int @-}

{-@ fitsBox :: x:a -> {b:Box c | size x <= bcap b} -> () @-}
fitsBox :: Sized a => a -> Box c -> ()
fitsBox _ _ = ()

{-@ fitsBoxWithRoom :: x:a -> {b:Box c | size x + 1 <= bcap b} -> () @-}
fitsBoxWithRoom :: Sized a => a -> Box c -> ()
fitsBoxWithRoom x b = fitsBox x b
