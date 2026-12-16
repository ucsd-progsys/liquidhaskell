{-@ LIQUID "--expect-error-containing=T2707.hs:24:13" @-}
-- | Unfolding a local function defined with @where@ doesn't make a wrong
-- spec provable (#2707).
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--etabeta" @-}

module T2707 where

{-@ reflect churchPair @-}
churchPair :: Int -> Int -> (Int -> Int -> Int) -> Int
churchPair x y f = f x y

{-@ reflect pi1 @-}
pi1 :: Int -> Int -> Int
pi1 a _ = a

{-@ reflect first @-}
first :: ((Int -> Int -> Int) -> Int) -> Int
first p = p pi1

{-@ check :: x:Int -> Int -> {v:Int | v == x + 1 } @-}
check :: Int -> Int -> Int
check x y = first p
  where p = churchPair x y
