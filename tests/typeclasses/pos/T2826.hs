{-@ LIQUID "--typeclass" @-}
-- | Specifications can use data constructors with --typeclass: list literals,
-- tuples, constructors from other modules and constructors of this module
-- (#2826).
module T2826 where

data P = P Int Int

{-@ empty :: Int -> {v:[Int] | v == []} @-}
empty :: Int -> [Int]
empty _ = []

{-@ one :: x:Int -> {v:[Int] | v == [x]} @-}
one :: Int -> [Int]
one x = [x]

{-@ wrap :: x:Int -> {v:Maybe Int | v == Just x} @-}
wrap :: Int -> Maybe Int
wrap x = Just x

{-@ none :: Int -> {v:Maybe Int | v == Nothing} @-}
none :: Int -> Maybe Int
none _ = Nothing

{-@ mkP :: x:Int -> y:Int -> {v:P | v == P x y} @-}
mkP :: Int -> Int -> P
mkP x y = P x y

{-@ pair :: x:Int -> y:Int -> {v:(Int, Int) | v == (x, y)} @-}
pair :: Int -> Int -> (Int, Int)
pair x y = (x, y)

{-@ triple :: x:Int -> y:Int -> z:Int -> {v:(Int, Int, Int) | v == (x, y, z)} @-}
triple :: Int -> Int -> Int -> (Int, Int, Int)
triple x y z = (x, y, z)
