module CoDataImportTransitive where

import CoDataImportMid

-- Transitive import of parameterized codata and an inductive box containing it.
{-@ unCoBox :: CoBox Int -> CoList Int @-}
unCoBox :: CoBox Int -> CoList Int
unCoBox (MkCoBox xs) = xs

{-@ useImportedCoList :: CoList Bool -> CoList Bool @-}
useImportedCoList :: CoList Bool -> CoList Bool
useImportedCoList xs = xs
