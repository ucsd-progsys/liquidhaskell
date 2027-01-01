{-@ LIQUID "--expect-error-containing=Non-regular recursive occurrence in codata declaration" @-}
module CoDataNonRegular where

{-@ codata Bad a @-}
data Bad a = Bad (Bad [a])
