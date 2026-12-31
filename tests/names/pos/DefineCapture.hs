-- | Variables of specs may be named like the functions that an imported module
-- defines in the logic, as @size@ and @empty@ of "Data.Set" or @rem@ of the
-- Prelude.
module DefineCapture where

import qualified Data.Set as S

data Box = Box Int

{-@ measure held :: Box -> Int
      held (Box size) = size
@-}

{-@ unbox :: b:Box -> {n:Int | n == held b} @-}
unbox :: Box -> Int
unbox (Box n) = n

{-@ below :: rem:Int -> {n:Int | n < rem} @-}
below :: Int -> Int
below x = x - 1

{-@ same :: empty:S.Set Int -> {s:S.Set Int | s == empty} @-}
same :: S.Set Int -> S.Set Int
same empty = empty

{-@ none :: {s:S.Set Int | s == S.empty} @-}
none :: S.Set Int
none = S.empty
