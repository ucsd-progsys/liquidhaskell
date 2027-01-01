{-@ LIQUID "--expect-error-containing=Unresolved recursive occurrence" @-}
module CoDataRecWrapper where

-- Recursive wrapper whose polarity cannot be resolved without a full
-- variance fixpoint analysis.
data Rec a = RBase a | RStep (Rec (a -> Int))

{-@ codata Bad a @-}
data Bad a = MkBad (Rec (Bad a))
