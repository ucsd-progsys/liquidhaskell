{-@ LIQUID "--reflection" @-}
module UnusedTypeLambda where

{-@ assume app :: (a -> {v:Int | v >= 0}) -> {v:Int | v >= 0} @-}
app :: (a -> Int) -> Int
app _ = 0

{-@ test :: b -> {v:Int | v >= 0} @-}
test :: b -> Int
test _ = app (\_ -> 1)
