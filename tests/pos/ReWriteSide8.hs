-- A lemma with three hypotheses, each matched by a different candidate, and
-- used backwards on the goal.
module ReWriteSide8 where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect p @-}
p :: Int -> Bool
p _ = True

{-@ opaque-reflect q @-}
q :: Int -> Int -> Bool
q _ _ = True

{-@ opaque-reflect r @-}
r :: Int -> Bool
r _ = True

{-@ opaque-reflect s @-}
s :: Int -> Int -> Bool
s _ _ = True

{-@ rewrite pqrs @-}
{-@ assume pqrs :: x:Int -> y:Int -> { p x => q x y => r y => s x y } @-}
pqrs :: Int -> Int -> ()
pqrs _ _ = ()

{-@ proof :: x:Int -> y:Int -> {v:() | p x} -> {w:() | r y}
      -> {u:() | q x y} -> {s x y} @-}
proof :: Int -> Int -> () -> () -> () -> ()
proof _ _ _ _ _ = ()
