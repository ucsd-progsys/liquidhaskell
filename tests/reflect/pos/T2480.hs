{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Reflection of functions with local recursive definitions (#2480).
module T2480 where

import Prelude hiding (foldr)
import Language.Haskell.Liquid.ProofCombinators
import T2480Lib

-- go captures f and z.
{-@ reflect foldr @-}
foldr :: (a -> b -> b) -> b -> [a] -> b
foldr f z = go
  where
    go [] = z
    go (x:xs) = f x (go xs)

{-@ reflect cons @-}
cons :: a -> [a] -> [a]
cons x xs = x : xs

{-@ foldrId :: xs:[a] -> { foldr cons [] xs == xs } @-}
foldrId :: [a] -> Proof
foldrId [] = trivial
foldrId (_:xs) = foldrId xs

-- Mutually recursive local definitions.
{-@ reflect countOdds @-}
countOdds :: Int -> [Int] -> Int
countOdds k = evens
  where
    evens [] = k
    evens (_:xs) = odds xs
    odds [] = k
    odds (_:xs) = 1 + evens xs

{-@ reflect sevens @-}
sevens :: [Int]
sevens = 7 : 7 : 7 : 7 : []

{-@ countOddsSevens :: { countOdds 0 sevens == 2 } @-}
countOddsSevens :: Proof
countOddsSevens = trivial

-- go captures the Ord dictionary.
{-@ reflect maxOr @-}
maxOr :: Ord a => a -> [a] -> a
maxOr d = go
  where
    go [] = d
    go (x:xs) = let m = go xs in if x > m then x else m

{-@ maxOrUpper :: d:Int -> xs:[Int] -> { d <= maxOr d xs } @-}
maxOrUpper :: Int -> [Int] -> Proof
maxOrUpper _ [] = trivial
maxOrUpper d (_:xs) = maxOrUpper d xs

-- len is local to go, which is local to sumLens.
{-@ reflect sumLens @-}
sumLens :: Int -> [[Int]] -> Int
sumLens k = go
  where
    go [] = k
    go (ys:yss) = len ys + go yss
      where
        len [] = 0
        len (_:zs) = 1 + len zs

{-@ reflect fives @-}
fives :: [[Int]]
fives = (5 : 5 : []) : (5 : []) : []

{-@ sumLensFives :: { sumLens 1 fives == 4 } @-}
sumLensFives :: Proof
sumLensFives = trivial

-- go is passed unapplied to another function.
{-@ reflect mapL @-}
mapL :: (a -> b) -> [a] -> [b]
mapL _ [] = []
mapL f (x:xs) = f x : mapL f xs

{-@ reflect lens @-}
lens :: [[a]] -> [Int]
lens = mapL go
  where
    go [] = 0
    go (_:xs) = 1 + go xs

{-@ lensFives :: { lens fives == cons 2 (cons 1 []) } @-}
lensFives :: Proof
lensFives = trivial

-- The local definition of a reflected function from another module.
{-@ lenPlusFives :: { lenPlus 1 fives == 3 } @-}
lenPlusFives :: Proof
lenPlusFives = trivial
