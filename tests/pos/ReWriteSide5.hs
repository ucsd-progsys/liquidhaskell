-- A global lemma is used by several constraints that share the trie nodes.
module ReWriteSide5 where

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

{-@ proof1 :: x:Int -> m0:[Int] -> m1:[Int] -> m2:[Int]
      -> {v:() | member x m0 && subsetOf m0 m1 && subsetOf m1 m2}
      -> {member x m1 && member x m2} @-}
proof1 :: Int -> [Int] -> [Int] -> [Int] -> () -> ()
proof1 _ _ _ _ _ = ()

{-@ proof2 :: x:Int -> m0:[Int] -> m1:[Int]
      -> {v:() | member x m0 && subsetOf m0 m1} -> {member x m1} @-}
proof2 :: Int -> [Int] -> [Int] -> () -> ()
proof2 _ _ _ _ = ()
