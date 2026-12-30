{-# OPTIONS_GHC -O1 #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

module MachineNumbers where

import Data.Int (Int32)

data Cell = Cell !Int32 !Bool

{-@ measure get @-}
{-@ get :: c:Cell -> {v:Int32 | v == get c} @-}
get :: Cell -> Int32
get (Cell x _) = x

{-@ next :: c:Cell -> {d:Cell | get d == get c + 2} @-}
next :: Cell -> Cell
next (Cell x b) = Cell (x + 1) b
