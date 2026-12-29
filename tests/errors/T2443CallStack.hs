{-@ LIQUID "--expect-error-containing=which cannot be used in the logic without --typeclass" @-}
{-@ LIQUID "--expect-error-containing=T2443CallStack.hs:12:20" @-}

-- | Without @--typeclass@, functions with a 'HasCallStack' constraint cannot
-- be opaque-reflected, since their results can depend on the call stack.
-- Otherwise @claim@ would be accepted even though it is @False@ at runtime
-- (#2443).
module T2443CallStack where

import GHC.Stack

{-@ opaque-reflect line @-}
line :: HasCallStack => Int -> Int
line _ = case getCallStack callStack of
  (_, l) : _ -> srcLocStartLine l
  []         -> 0

{-@ claim :: { v:Bool | v } @-}
claim :: Bool
claim =
  line 0 ==
    line 0
