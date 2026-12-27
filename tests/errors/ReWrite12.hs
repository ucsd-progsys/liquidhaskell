{-@ LIQUID "--expect-error-containing=left side of an equality is not a component" @-}
module ReWrite12 where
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
{-@ bad :: x : Int -> y : Int -> { (p x => q x) <=> f y } @-}
bad :: Int -> Int -> ()
bad _ _ = ()
