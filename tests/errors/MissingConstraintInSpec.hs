{-@ LIQUID "--expect-error-containing=Could not deduce" @-}
{-@ LIQUID "--expect-error-containing=MissingConstraintInSpec.hs:12:17" @-}
{-@ LIQUID "--typeclass" @-}
module MissingConstraintInSpec where

class HasNat a where
  {-@ nat :: a -> Nat @-}
  nat :: a -> Int

-- The specification of double uses nat, but HasDouble does not imply HasNat
class HasDouble a where
  {-@ double :: x:a -> {v:Int | v == nat x + nat x} @-}
  double :: a -> Int

instance HasNat Bool where
  nat False = 0
  nat True  = 1

instance HasDouble Bool where
  double b = nat b + nat b
