{-@ LIQUID "--expect-error-containing=T2714.hs:10:18" @-}
{-@ LIQUID "--expect-error-containing=T2714.hs:14:26" @-}
-- | The right-hand side of a pattern binding that binds no variables is
-- still checked, even though nothing uses it (#2714).
module T2714 where

{-@ unit :: Nat -> Nat -> () @-}
unit :: Int -> Int -> ()
unit x y =
  let () = error "e" in ()

{-@ wild :: Nat -> Nat -> () @-}
wild :: Int -> Int -> ()
wild x y = let _ = error "e" in ()
