{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- | The names in the annotations that lift definitions to the logic are those of
-- fields and top-level functions, even when a local variable of the same name is
-- defined after them.
module LiftedNamedLikeLocal where

data Note = Note { flagged :: Bool, items :: [Int] }

{-@ measure flagged @-}

{-@ flag :: Note -> {n:Note | flagged n} @-}
flag :: Note -> Note
flag n = Note True (items n)

twice :: Int -> Int
twice x = x + x

{-@ inline twice @-}

{-@ double :: x:Int -> {v:Int | v == twice x} @-}
double :: Int -> Int
double x = 2 * x

next :: Int -> Int
next x = x + 1

{-@ reflect next @-}

{-@ after :: x:Int -> {v:Int | v == next x} @-}
after :: Int -> Int
after x = 1 + x

previous :: Int -> Int
previous x = x - 1

{-@ define previous x = (x - 1) @-}

{-@ before :: x:Int -> {v:Int | v == previous x} @-}
before :: Int -> Int
before x = x - 1

locals :: Int -> Int
locals x = flagged + flagged + twice + twice + next + next + previous + previous
  where
    flagged = x * 2
    twice = x * 3
    next = x * 4
    previous = x * 5
