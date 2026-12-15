{-@ LIQUID "--expect-error-containing=T2826.hs:15:1" @-}
{-@ LIQUID "--expect-error-containing=T2826.hs:19:1" @-}
{-@ LIQUID "--expect-error-containing=T2826.hs:23:1" @-}
{-@ LIQUID "--expect-error-containing=T2826.hs:27:1" @-}
{-@ LIQUID "--expect-error-containing=T2826.hs:31:1" @-}
{-@ LIQUID "--typeclass" @-}
-- | Wrong specifications with data constructors are rejected with --typeclass
-- (#2826).
module T2826 where

data P = P Int Int

{-@ one :: x:Int -> {v:[Int] | v == [x + 1]} @-}
one :: Int -> [Int]
one x = [x]

{-@ nonEmpty :: x:Int -> {v:[Int] | v == []} @-}
nonEmpty :: Int -> [Int]
nonEmpty x = [x]

{-@ wrap :: x:Int -> {v:Maybe Int | v == Nothing} @-}
wrap :: Int -> Maybe Int
wrap x = Just x

{-@ mkP :: x:Int -> y:Int -> {v:P | v == P y x} @-}
mkP :: Int -> Int -> P
mkP x y = P x y

{-@ pair :: x:Int -> y:Int -> {v:(Int, Int) | v == (y, x)} @-}
pair :: Int -> Int -> (Int, Int)
pair x y = (x, y)
