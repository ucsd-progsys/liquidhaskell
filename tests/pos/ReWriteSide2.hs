-- The conclusion of an instantiated lemma becomes a candidate, so that it
-- can be used to instantiate the lemma again.
module ReWriteSide2 where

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

{-@ proof :: x:Int -> m0:[Int] -> m1:[Int] -> m2:[Int]
      -> {v:() | member x m0 && subsetOf m0 m1 && subsetOf m1 m2}
      -> {member x m2} @-}
proof :: Int -> [Int] -> [Int] -> [Int] -> () -> ()
proof _ _ _ _ _ = ()
