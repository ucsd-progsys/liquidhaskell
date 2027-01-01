{-@ LIQUID "--expect-error-containing=Negative occurence" @-}
module CoDataContra where

data Contra a = Contra (a -> Int)

{-@ codata Bad a @-}
data Bad a = MkBad (Contra (Bad a))
