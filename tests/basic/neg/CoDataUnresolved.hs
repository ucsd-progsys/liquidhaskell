{-@ LIQUID "--expect-error-containing=Unknown locally-defined type constructor" @-}
module CoDataUnresolved where

{-@ codata DoesNotExist a @-}
data Dummy = Dummy
