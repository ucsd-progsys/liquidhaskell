{-@ LIQUID "--expect-error-containing=The variable p cannot be instantiated: it only occurs as a component by itself" @-}
module ReWrite10 where
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ reflect f @-}
f :: Int -> Bool
f _ = True

-- Reject bare-variable hypotheses
{-@ rewrite bad @-}
{-@ bad :: p : Bool -> x : Int -> { p => f x } @-}
bad :: Bool -> Int -> ()
bad _ _ = ()
