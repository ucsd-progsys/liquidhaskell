{-@ LIQUID "--expect-error-containing=Unsupported non-vanilla codata declaration" @-}
{-# LANGUAGE ExistentialQuantification #-}

module CoDataExistential where

{-@ codata Bad a @-}
data Bad a = forall b. MkBad a b
