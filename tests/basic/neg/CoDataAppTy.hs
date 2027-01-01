{-@ LIQUID "--expect-error-containing=Unresolved recursive occurrence" @-}
{-@ LIQUID "--no-positivity-check" @-}
module CoDataAppTy where

-- Higher-kinded type-variable application wrapping the codata type itself.
-- Polarity of `f` is unknown, so checkIndirectNegativeCoData must reject it
-- conservatively even when the general positivity check is disabled.
{-@ codata Bad f @-}
data Bad f = MkBad (f (Bad f))
