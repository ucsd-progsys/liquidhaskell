{-@ LIQUID "--expect-error-containing=Unresolved recursive occurrence" @-}
{-# LANGUAGE TypeFamilies #-}
module CoDataOpaque where

type family F a

{-@ codata Bad a @-}
data Bad a = MkBad (F (Bad a))
