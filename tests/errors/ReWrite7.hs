{-@ LIQUID "--expect-error-containing=The variable y cannot be instantiated: it does not occur in the lemma" @-}
module ReWrite7 where
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ reflect f @-}
f :: [Int] -> Bool
f []      = True
f (x:xs) = f xs

{-@ reflect g @-}
g :: [Int] -> Bool
g _ = False

-- Reject variables that occur in no component
{-@ rewrite bad @-}
{-@ bad :: x : [Int] -> y : [Int] -> { f x = g x } @-}
bad :: [Int] -> [Int] -> ()
bad _ _ = ()
