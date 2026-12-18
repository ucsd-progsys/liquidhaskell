{-@ LIQUID "--expect-error-containing=T2833.hs:19:1" @-}
{-@ LIQUID "--typeclass" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The opaque-reflected function with a class constraint is uninterpreted, so
-- a wrong claim about it is rejected (#2833).
module T2833 where

helper :: Show a => a -> Int
helper x = length (show x)

{-@ reflect g @-}
g :: Bool -> Int
g b = helper b

{-@ notG :: b:Bool -> {v:Int | v == g b} @-}
notG :: Bool -> Int
notG b = helper b + 1
