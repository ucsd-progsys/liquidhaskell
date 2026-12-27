-- Candidates mentioning set operations are elaborated to arrays, but lemma
-- conclusions use the set symbols. They must still match.
module ReWriteSetSub where

import Data.Set (Set)
import qualified Data.Set as Set

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect nonEmpty @-}
nonEmpty :: Set Int -> Bool
nonEmpty _ = True

{-@ rewrite subLemma @-}
{-@ assume subLemma :: a:Set Int -> b:Set Int -> {nonEmpty a => Set.isSubsetOf a b} @-}
subLemma :: Set Int -> Set Int -> ()
subLemma _ _ = ()

{-@ proof :: a:Set Int -> b:Set Int -> {v:() | nonEmpty a} -> {Set.isSubsetOf a b} @-}
proof :: Set Int -> Set Int -> () -> ()
proof _ _ _ = ()
