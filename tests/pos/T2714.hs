-- | Pattern bindings that bind no variables are checked, and a correct one is
-- still accepted (#2714).
module T2714 where

{-@ unit :: Nat -> Nat -> () @-}
unit :: Int -> Int -> ()
unit x y = let () = () in ()

{-@ checked :: Nat -> () @-}
checked :: Int -> ()
checked x = let () = check x in ()

{-@ check :: Nat -> () @-}
check :: Int -> ()
check _ = ()
