{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443ImplicitParam.hs:11:13" @-}
{-@ LIQUID "--reflection" @-}
{-# LANGUAGE ImplicitParams #-}

-- | Without @--typeclass@, functions that use implicit parameters cannot be
-- reflected. Otherwise @a@ and @b@ would get the same refinement, and @claim@
-- would be accepted even though it is @False@ at runtime (#2443).
module T2443ImplicitParam where

{-@ reflect f @-}
f :: (?x :: Int) => Int -> Int
f y = ?x + y

{-@ a :: { v:Int | v == f 0 } @-}
a :: Int
a = let ?x = 1 in f 0

{-@ b :: { v:Int | v == f 0 } @-}
b :: Int
b = let ?x = 2 in f 0

{-@ claim :: { v:Bool | v } @-}
claim :: Bool
claim = a == b
