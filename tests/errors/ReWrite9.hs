{-@ LIQUID "--expect-error-containing=left side of an equality is not a component" @-}
module ReWrite9 where
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ reflect f @-}
f :: Int -> Bool
f _ = True

-- Reject equality sides that are equalities
{-@ rewrite bad @-}
{-@ bad :: x : Int -> y : Int -> z : Bool -> { (f x == f y) == z } @-}
bad :: Int -> Int -> Bool -> ()
bad _ _ _ = ()
