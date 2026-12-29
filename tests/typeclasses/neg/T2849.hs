{-@ LIQUID "--expect-error-containing=T2849.hs:39:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Wrong claims about functions that use instance dictionaries built from
-- other instances, like @HasInt [Bool]@ from @HasInt a => HasInt [a]@ (#2849).
module T2849 where

class HasInt a where
  {-@ int :: a -> Int @-}
  int :: a -> Int

instance HasInt Bool where
  int _ = 0

instance HasInt a => HasInt [a] where
  int []      = 1
  int (x : _) = 1 + int x

{-@ reflect k @-}
k :: Bool -> Int
k b = int [b]

-- | The dictionary of @HasInt [[Bool]]@ is built from the one of
-- @HasInt [Bool]@.
{-@ reflect k2 @-}
k2 :: Bool -> Int
k2 b = int [[b]]

-- | The dictionary of @HasInt [a]@ is built from the argument.
{-@ reflect k3 @-}
k3 :: HasInt a => a -> Int
k3 x = int [x]

-- | None of these claims hold, so their disjunction is rejected.
{-@ wrong :: { not (k True /= 0 && k2 True /= 1 && k3 True /= 0) } @-}
wrong :: ()
wrong = ()
