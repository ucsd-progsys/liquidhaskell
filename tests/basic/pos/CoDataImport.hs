module CoDataImport where

import CoDataImportLib

{-@ useCoList :: CoList Int -> CoList Int @-}
useCoList :: CoList Int -> CoList Int
useCoList xs = xs
