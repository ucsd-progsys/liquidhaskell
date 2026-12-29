{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

module SpecsOfBase where

{-@ indices :: xs:[a] -> [{i:Int | 0 <= i && i < len xs}] @-}
indices :: [a] -> [Int]
indices xs = [0 .. length xs]
