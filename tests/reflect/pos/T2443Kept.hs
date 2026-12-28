{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- | Without @--typeclass@, functions can still be reflected when their
-- dictionaries carry no choice of instance: implicit parameters like
-- 'HasCallStack', equalities, and embedded classes like 'Ord' (#2443).
module T2443Kept where

import GHC.Stack (HasCallStack)

{-@ reflect inc @-}
inc :: HasCallStack => Int -> Int
inc x = x + 1

{-@ reflect withStack @-}
withStack :: HasCallStack => Int -> Int
withStack x = inc x

{-@ reflect incEq @-}
incEq :: a ~ Int => a -> Int
incEq x = x + 1

{-@ reflect withOrd @-}
withOrd :: Ord a => a -> a -> Bool
withOrd x y = x < y

{-@ kept :: { withStack 1 == 2 && withOrd 1 2 } @-}
kept :: ()
kept = ()
