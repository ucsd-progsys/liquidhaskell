{-@ LIQUID "--expect-error-containing=AbsRefFunSynonym.hs:9:10" @-}

-- Test for issue #2872: applying an abstract refinement to a type synonym of a
-- function type used to panic without a source location.
module AbsRefFunSynonym where

type F = Int -> Int

{-@ f :: F <{\x -> true}> @-}
f :: F
f x = x
