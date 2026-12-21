{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
module ReWrite11 where

-- Lemma shapes that are valid components
{-@ reflect f @-}
f :: Int -> Int
f x = x

{-@ reflect g @-}
g :: Int -> Int
g x = x

{-@ reflect p @-}
p :: Int -> Bool
p _ = True

{-@ reflect q @-}
q :: Int -> Bool
q _ = True

{-@ rewrite orLemma @-}
{-@ assume orLemma :: x : Int -> { p x || q x } @-}
orLemma :: Int -> ()
orLemma _ = ()

{-@ rewrite notLemma @-}
{-@ assume notLemma :: x : Int -> { not (p x) => q x } @-}
notLemma :: Int -> ()
notLemma _ = ()

{-@ rewrite twoVars @-}
{-@ assume twoVars :: x : Int -> y : Int -> { f x = g y } @-}
twoVars :: Int -> Int -> ()
twoVars _ _ = ()

{-@ rewrite splitConj @-}
{-@ assume splitConj :: x : Int -> { p x && q x => p x && q x } @-}
splitConj :: Int -> ()
splitConj _ = ()

{-@ test :: x : Int -> { p x || q x } @-}
test :: Int -> ()
test _ = ()
