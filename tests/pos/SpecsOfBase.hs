-- | This module tests that the specs of these functions of base say enough.
module SpecsOfBase where

import Control.Applicative ((<|>))
import Data.Maybe (fromMaybe)

{-@ indices :: xs:[a] -> {v:[{i:Int | 0 <= i && i < len xs}] | len v == len xs} @-}
indices :: [a] -> [Int]
indices xs = [0 .. length xs - 1]

{-@ orOne :: {m:Maybe Int | isJust m => fromJust m > 0} -> {n:Int | n > 0} @-}
orOne :: Maybe Int -> Int
orOne = fromMaybe 1

{-@ firstOf :: x:Int -> b:Maybe Int -> {m:Maybe Int | m == Just x} @-}
firstOf :: Int -> Maybe Int -> Maybe Int
firstOf x b = Just x <|> b

{-@ secondOf :: b:Maybe Int -> {m:Maybe Int | m == b} @-}
secondOf :: Maybe Int -> Maybe Int
secondOf b = Nothing <|> b

-- 'scanl1' and 'scanr1' are total: they return [] on [].
{-@ sums :: xs:[Int] -> {v:[Int] | len v == len xs} @-}
sums :: [Int] -> [Int]
sums xs = scanl1 (+) (scanr1 (+) xs)

{-@ spanned :: xs:[Int] -> {n:Int | n == len xs} @-}
spanned :: [Int] -> Int
spanned xs = case span (> 0) xs of (ys, zs) -> length ys + length zs

{-@ afterBreak :: xs:[Int] -> {v:[Int] | len v <= len xs} @-}
afterBreak :: [Int] -> [Int]
afterBreak xs = snd (break (> 0) xs)
