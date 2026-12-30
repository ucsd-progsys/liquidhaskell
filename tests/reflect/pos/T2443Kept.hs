{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- | Without @--typeclass@, functions can still be reflected when they only use
-- equalities, the dictionaries of embedded classes like 'Ord', and the call
-- stacks passed to 'error', which is not reachable (#2443).
module T2443Kept where

{-@ reflect incEq @-}
incEq :: a ~ Int => a -> Int
incEq x = x + 1

{-@ reflect withOrd @-}
withOrd :: Ord a => a -> a -> Bool
withOrd x y = x < y

{-@ reflect hd @-}
{-@ hd :: { xs:[a] | len xs > 0 } -> a @-}
hd :: [a] -> a
hd (x:_) = x
hd []    = error "empty"

{-@ kept :: { withOrd 1 2 && hd [3] == 3 } @-}
kept :: ()
kept = ()
