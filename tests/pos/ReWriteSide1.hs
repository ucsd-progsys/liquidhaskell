-- A lemma with hypotheses and a non-equational conclusion is instantiated
-- by matching its components against the goal and the hypotheses.
module ReWriteSide1 where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect member @-}
member :: Int -> [Int] -> Bool
member _ _ = True

{-@ opaque-reflect subsetOf @-}
subsetOf :: [Int] -> [Int] -> Bool
subsetOf _ _ = True

{-@ rewrite memberSub @-}
{-@ assume memberSub :: x:Int -> m0:[Int] -> m1:[Int]
      -> { member x m0 => subsetOf m0 m1 => member x m1 } @-}
memberSub :: Int -> [Int] -> [Int] -> ()
memberSub _ _ _ = ()

{-@ proof :: x:Int -> m0:[Int] -> m1:[Int]
      -> {v:() | member x m0 && subsetOf m0 m1} -> {member x m1} @-}
proof :: Int -> [Int] -> [Int] -> () -> ()
proof _ _ _ _ = ()
