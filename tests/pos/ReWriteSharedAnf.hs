-- The ANF binder for @mk s@ is introduced at a node shared by the constraints
-- of both conjuncts of the postcondition. It must be inlined there too, or
-- the lemma chain of the second conjunct cannot be completed.
module ReWriteSharedAnf where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect key @-}
key :: Int -> Int
key x = x

{-@ opaque-reflect un @-}
un :: Int -> Int -> Int
un x _ = x

{-@ opaque-reflect sub @-}
sub :: Int -> Int -> Bool
sub _ _ = True

{-@ opaque-reflect covers @-}
covers :: Int -> Int -> Bool
covers _ _ = True

{-@ assume mk :: s:Int -> {v:Int | key v == s} @-}
mk :: Int -> Int
mk s = s

{-@ assume lemUnSub :: a:Int -> b:Int -> {c:Int | un a b == c} -> {sub a c} @-}
lemUnSub :: Int -> Int -> Int -> ()
lemUnSub _ _ _ = ()

{-@ assume lemSubCovers :: s:Int -> {a:Int | s == key a} -> {b:Int | sub a b}
                        -> {covers s b} @-}
lemSubCovers :: Int -> Int -> Int -> ()
lemSubCovers _ _ _ = ()

{-@ assume lemUnSub2 :: a:Int -> b:Int -> {c:Int | un a b == c} -> {sub b c} @-}
lemUnSub2 :: Int -> Int -> Int -> ()
lemUnSub2 _ _ _ = ()

{-@ rewriteWith h [lemUnSub, lemSubCovers, lemUnSub2]
    h :: s:Int -> m:Int -> {v:Int | sub m v && covers s v} @-}
h :: Int -> Int -> Int
h s m = un (mk s) m
