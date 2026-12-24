{-@ LIQUID "--expect-error-containing=ReWriteSide3.hs:31:1" @-}

-- The side condition does not hold, so the rewrite must not apply.
module ReWriteSide3 where

{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

{-@ opaque-reflect member @-}
member :: Int -> [Int] -> Bool
member _ _ = True

{-@ opaque-reflect subsetOf @-}
subsetOf :: [Int] -> [Int] -> Bool
subsetOf _ _ = True

{-@ opaque-reflect lookup' @-}
lookup' :: Int -> [Int] -> Int
lookup' _ _ = 0

{-@ rewrite lookupSub @-}
{-@ assume lookupSub :: x:Int -> m0:[Int] -> m1:[Int]
      -> { member x m0 => subsetOf m0 m1 => lookup' x m0 == lookup' x m1 } @-}
lookupSub :: Int -> [Int] -> [Int] -> ()
lookupSub _ _ _ = ()

{-@ proof :: x:Int -> m0:[Int] -> m1:[Int]
      -> {v:() | member x m0}
      -> {lookup' x m0 == lookup' x m1} @-}
proof :: Int -> [Int] -> [Int] -> () -> ()
proof _ _ _ _ = ()
