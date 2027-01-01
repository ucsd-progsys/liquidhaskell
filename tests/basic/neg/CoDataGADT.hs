{-@ LIQUID "--expect-error-containing=Unsupported non-vanilla codata declaration" @-}
{-# LANGUAGE GADTs #-}

module CoDataGADT where

{-@ codata Bad a @-}
data Bad a where
  MkBad :: Int -> Bad Int
