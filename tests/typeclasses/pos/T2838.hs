-- | A module that is not checked with @--typeclass@ can import a module where
-- a class is lifted (#2838).
module T2838 where

import T2838Lib

{-@ two :: {v:Int | v == 2} @-}
two :: Int
two = 2

intOf :: Bool -> Int
intOf b = int b
