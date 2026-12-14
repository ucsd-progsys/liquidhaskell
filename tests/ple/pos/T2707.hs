-- | A local function defined with @where@ or @let@ is unfolded by PLE
-- like the expression it names (#2707).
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

{-@ check :: x:Int -> Int -> {v:Int | v == x } @-}
check :: Int -> Int -> Int
check x y = first p
  where p = churchPair x y

{-@ checkLet :: x:Int -> Int -> {v:Int | v == x } @-}
checkLet :: Int -> Int -> Int
checkLet x y = let p = churchPair x y in first p
