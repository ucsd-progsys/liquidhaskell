-- A lemma whose conclusion feeds its own hypothesis must not make the
-- candidate set grow forever.
module ReWriteSideTerm where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect member @-}
member :: Int -> [Int] -> Bool
member _ _ = True

{-@ opaque-reflect grow @-}
grow :: [Int] -> [Int]
grow m = m

{-@ rewrite memberGrow @-}
{-@ assume memberGrow :: x:Int -> m:[Int] -> { member x m => member x (grow m) } @-}
memberGrow :: Int -> [Int] -> ()
memberGrow _ _ = ()

{-@ proof :: x:Int -> m:[Int] -> {v:() | member x m} -> {member x (grow (grow m))} @-}
proof :: Int -> [Int] -> () -> ()
proof _ _ _ = ()
