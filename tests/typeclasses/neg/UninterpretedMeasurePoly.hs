{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--expect-error-containing=is not a subtype of the required type" @-}
-- | A refinement can use a class method together with a polymorphic measure
-- that has no Haskell definition (#2791).
module UninterpretedMeasurePoly where

class Sized a where
  {-@ size :: a -> Nat @-}
  size :: a -> Int

data Box b = Box b

{-@ measure bcap :: Box b -> Int @-}

{-@ fitsBox :: x:a -> {b:Box c | size x <= bcap b} -> () @-}
fitsBox :: Sized a => a -> Box c -> ()
fitsBox _ _ = ()

{-@ fitsBoxShort :: x:a -> {b:Box c | size x <= bcap b + 1} -> () @-}
fitsBoxShort :: Sized a => a -> Box c -> ()
fitsBoxShort x b = fitsBox x b
