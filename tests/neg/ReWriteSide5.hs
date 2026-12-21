{-@ LIQUID "--expect-error-containing=ReWriteSide5.hs:24:1" @-}

-- The hypothesis p x does not hold, so q x is not derived.
module ReWriteSide5 where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect p @-}
p :: Int -> Bool
p _ = True

{-@ opaque-reflect q @-}
q :: Int -> Bool
q _ = True

{-@ rewrite pq @-}
{-@ assume pq :: x:Int -> { p x => q x } @-}
pq :: Int -> ()
pq _ = ()

{-@ proof :: x:Int -> {v:() | not (p x)} -> {q x} @-}
proof :: Int -> () -> ()
proof _ _ = ()
