{-@ LIQUID "--expect-error-containing=T2863.hs:12:1" @-}
{-@ LIQUID "--expect-error-containing=T2863.hs:25:1" @-}
{-@ LIQUID "--typeclass" @-}

-- | Logic functions can be used in specifications with --typeclass: class
-- measures like @len@, and measures whose type variables are applied to
-- arguments (#2863).
module T2863 where

{-@ g :: xs:[a] -> { v:Int | v == len xs + 1 } @-}
g :: [a] -> Int
g = length

-- | The type variables @t@ and @m@ of @hk@ have higher kinds.
newtype T m a = T (m a)

{-@ measure hk :: t m a -> Int @-}

{-@ assume hkT :: x:T [] Int -> { v:Int | v == hk x } @-}
hkT :: T [] Int -> Int
hkT _ = 0

{-@ hkT' :: x:T [] Int -> { v:Int | v == hk x + 1 } @-}
hkT' :: T [] Int -> Int
hkT' x = hkT x
