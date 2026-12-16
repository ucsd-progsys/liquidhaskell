{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A reflected function can call a function with a class constraint that is
-- not reflected. The latter is opaque-reflected with its dictionary as an
-- argument (#2833).
module T2833 where

helper :: Show a => a -> Int
helper x = length (show x)

{-@ reflect g @-}
g :: Bool -> Int
g b = helper b

{-@ sameAsG :: b:Bool -> {v:Int | v == g b} @-}
sameAsG :: Bool -> Int
sameAsG b = helper b

-- The case from #2744: the reflected instance method calls print.
class Logger a where
  {-@ logIt :: a -> IO () @-}
  logIt :: a -> IO ()

instance Logger Bool where
  logIt b = print b
