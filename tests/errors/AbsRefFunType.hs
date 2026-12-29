{-@ LIQUID "--expect-error-containing=AbsRefFunType.hs:7:10" @-}

-- Test for issue #2872: the error for applying an abstract refinement to a
-- function type used to have no source location.
module AbsRefFunType where

{-@ f :: (Int -> Int)<{\x -> true}> @-}
f :: Int -> Int
f x = x
