module CoDataImportLib where

{-@ codata CoList a @-}
data CoList a = CoNil | CoCons a (CoList a)
