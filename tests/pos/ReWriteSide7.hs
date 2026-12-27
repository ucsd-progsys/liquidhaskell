-- A conjunction in the hypotheses and one in the conclusion are split, and
-- the lemma is used for each conjunct.
module ReWriteSide7 where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect p @-}
p :: Int -> Bool
p _ = True

{-@ opaque-reflect q @-}
q :: Int -> Bool
q _ = True

{-@ opaque-reflect r @-}
r :: Int -> Bool
r _ = True

{-@ rewrite pqr @-}
{-@ assume pqr :: x:Int -> { p x && q x => q x && r x } @-}
pqr :: Int -> ()
pqr _ = ()

{-@ proof :: x:Int -> {v:() | p x && q x} -> {r x} @-}
proof :: Int -> () -> ()
proof _ _ = ()
