{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
-- | The parameter @empty@ is not the empty set of "Data.Set".
module DefineCapture where

import qualified Data.Set as S

{-@ same :: empty:S.Set Int -> {s:S.Set Int | s == empty} @-}
same :: S.Set Int -> S.Set Int

-- Accepted when @empty@ in the spec was read as @S.empty@.
same _ = S.empty
