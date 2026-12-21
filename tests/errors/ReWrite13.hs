{-@ LIQUID "--expect-error-containing=The variable y cannot be instantiated: it does not occur in the lemma" @-}
module ReWrite13 where
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ reflect f @-}
f :: Int -> Bool
f _ = True

{-@ reflect g @-}
g :: Int -> Bool
g _ = False

{-@ reflect p @-}
p :: Int -> Bool
p _ = True

{-@ reflect q @-}
q :: Int -> Bool
q _ = True

{-@ rewrite bad @-}
{-@ bad :: x : Int -> y : Int -> { p x => q x } @-}
bad :: Int -> Int -> ()
bad _ _ = ()
