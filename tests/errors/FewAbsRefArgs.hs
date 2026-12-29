{-@ LIQUID "--expect-error-containing=expects 2 abstract refinement argument(s)" @-}

-- Test for issue #297: a type constructor that declares two abstract
-- refinement parameters is given only one. This used to panic with
-- "meets: unbalanced rs" and no source location.

module FewAbsRefArgs where

{-@ data T a <p :: a -> Bool, q :: a -> Bool> = MkT { tx :: a } @-}
data T a = MkT a

{-@ f :: forall <p :: a -> Bool>. T <p> a -> a @-}
f :: T a -> a
f (MkT x) = x
