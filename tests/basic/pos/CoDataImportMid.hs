module CoDataImportMid (module CoDataImportLib, CoBox(..)) where

import CoDataImportLib

-- Inductive datatype containing a field of a parameterized imported codata type.
data CoBox a = MkCoBox (CoList a)
