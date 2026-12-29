module UnboxedVector where

import qualified Data.Vector.Unboxed as U

{-@ firstOr :: Int -> U.Vector Int -> Int @-}
firstOr :: Int -> U.Vector Int -> Int
firstOr d v = if U.null v then d else v U.! 0

{-@ rest :: {v:U.Vector Double | 0 < U.uvlen v} -> {w:U.Vector Double | U.uvlen w == U.uvlen v - 1} @-}
rest :: U.Vector Double -> U.Vector Double
rest v = U.slice 1 (U.length v - 1) v

{-@ none :: {v:U.Vector Int | U.uvlen v == 0} @-}
none :: U.Vector Int
none = U.empty

{-@ firstTwo :: {v:U.Vector Int | 2 <= U.uvlen v} -> {w:U.Vector Int | U.uvlen w == 2} @-}
firstTwo :: U.Vector Int -> U.Vector Int
firstTwo = U.unsafeSlice 0 2

-- No division by zero, as is known from the elements of the vector.
{-@ divideTen :: U.Vector {n:Int | 0 < n} -> Bool @-}
divideTen :: U.Vector Int -> Bool
divideTen = U.all (\n -> 10 `div` n > 1)

-- The indices given to 'U.unsafeIndex' are known from the elements of the vector.
{-@ pick :: v:U.Vector Double -> is:U.Vector {i:Int | 0 <= i && i < U.uvlen v} -> {w:U.Vector Double | U.uvlen w == U.uvlen is} @-}
pick :: U.Vector Double -> U.Vector Int -> U.Vector Double
pick v is = U.map (U.unsafeIndex v) is

{-@ reversed :: v:U.Vector Double -> {w:U.Vector Double | U.uvlen w == U.uvlen v} @-}
reversed :: U.Vector Double -> U.Vector Double
reversed v = U.unsafeBackpermute v (U.map (\i -> n - 1 - i) (U.enumFromN 0 n))
  where n = U.length v

{-@ starts :: xs:[Int] -> {v:U.Vector Int | U.uvlen v == len xs} @-}
starts :: [Int] -> U.Vector Int
starts xs = U.prescanl' (+) 0 (U.fromList xs)

{-@ two :: {n:Int | n > 0} @-}
two :: Int
two = U.head (U.replicate 3 2)

{-@ weights :: v:U.Vector Int -> {w:U.Vector {n:Int | 0 <= n} | U.uvlen w == U.uvlen v} @-}
weights :: U.Vector Int -> U.Vector Int
weights = U.imap (\i _ -> i)
