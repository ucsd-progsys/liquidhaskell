{-@ LIQUID "--expect-error-containing=cannot be instantiated: it only occurs as a component by itself" @-}
module ReWrite14 where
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
{-@ bad :: x : Int -> y : Int -> { x = y } @-}
bad :: Int -> Int -> ()
bad _ _ = ()
