{-@ LIQUID "--expect-error-containing=Illegal qualifier specification for `Bad`" @-}
-- Liquid Fixpoint ignores ill-sorted qualifiers, so they are rejected
-- instead of being dropped silently (#2851).
module IllSortedQualifier where

{-@ qualif Bad(v:Int, x:Bool) { v > x } @-}

f :: Int -> Int
f x = x + 1
