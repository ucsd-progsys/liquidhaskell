{-@ LIQUID "--expect-error-containing=expects 2 abstract refinement argument(s)" @-}

-- Test for issue #297: like FewAbsRefArgs, but the type constructor with too
-- few abstract refinement arguments is in a field of a data declaration.

module FewAbsRefArgsField where

{-@ data T a <p :: a -> Bool, q :: a -> Bool> = MkT { tx :: a } @-}
data T a = MkT a

{-@ data U = MkU { u :: T <{\x -> x > 0}> Int } @-}
data U = MkU { u :: T Int }
