{-@ LIQUID "--typeclass" @-}

-- | Logic functions can be used in specifications with --typeclass: class
-- measures like @len@, and measures whose type variables are applied to
-- arguments (#2863).
module T2863 where

{-@ g :: xs:[a] -> { v:Int | v == len xs } @-}
g :: [a] -> Int
g = length

{-@ append :: xs:[a] -> ys:[a] -> { v:[a] | len v == len xs + len ys } @-}
append :: [a] -> [a] -> [a]
append [] ys = ys
append (x:xs) ys = x : append xs ys

-- | @len@ together with a method of a lifted class.
class Sized a where
  size :: a -> Int

instance Sized Bool where
  size _ = 1

{-@ sizes :: x:Bool -> xs:[Bool] -> { v:Int | v == size x + len xs } @-}
sizes :: Bool -> [Bool] -> Int
sizes x xs = size x + length xs

-- | The type variables @t@ and @m@ of @hk@ have higher kinds.
newtype T m a = T (m a)

{-@ measure hk :: t m a -> Int @-}

{-@ assume hkT :: x:T [] Int -> { v:Int | v == hk x } @-}
hkT :: T [] Int -> Int
hkT _ = 0

{-@ hkT' :: x:T [] Int -> { v:Int | v == hk x } @-}
hkT' :: T [] Int -> Int
hkT' x = hkT x
