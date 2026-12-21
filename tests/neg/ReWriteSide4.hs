{-@ LIQUID "--expect-error-containing=ReWriteSide4.hs:24:1" @-}

-- The lemma cannot be used backwards: q x does not give p x.
module ReWriteSide4 where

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

{-@ proof :: x:Int -> {v:() | q x} -> {p x} @-}
proof :: Int -> () -> ()
proof _ _ = ()
