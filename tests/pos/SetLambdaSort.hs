-- A lambda whose binder has a set sort, in an expression elaborated by PLE,
-- must have the binder sort encoded like the rest of the expression.
module SetLambdaSort where

import Data.Set (Set)
import qualified Data.Set as Set

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ reflect app @-}
app :: (Set Int -> Set Int) -> Set Int -> Set Int
app f s = f s

{-@ reflect ins @-}
ins :: Int -> Set Int -> Set Int
ins x s = Set.insert x s
{-@ h :: x:Int -> s:Set Int -> {v:Set Int | Set.isSubsetOf s s} @-}
h :: Int -> Set Int -> Set Int
h x s = app (\t -> ins x t) s
