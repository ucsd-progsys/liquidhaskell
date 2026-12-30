{-# OPTIONS_GHC -fplugin=LiquidHaskell #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
module Data.Vector.Unboxed_LHAssumptions where

import Data.Vector.Unboxed (Unbox, Vector)
import qualified Data.Vector.Unboxed

{-@
data variance Data.Vector.Unboxed.Vector covariant

measure uvlen :: Data.Vector.Unboxed.Vector a -> Int

invariant {v:Data.Vector.Unboxed.Vector a | 0 <= uvlen v}

assume Data.Vector.Unboxed.length :: Unbox a => x:Vector a -> {n:Nat | n == uvlen x}
assume Data.Vector.Unboxed.null   :: Unbox a => x:Vector a -> {b:Bool | b <=> uvlen x == 0}
assume Data.Vector.Unboxed.empty  :: Unbox a => {x:Vector a | uvlen x == 0}

// The predicates p and q keep what is known of the elements. Unlike with the
// boxed vectors, a type variable does not suffice because of the constraint on it.

assume Data.Vector.Unboxed.!           :: forall a <p :: a -> Bool>. Unbox a => x:Vector (a<p>) -> {i:Nat | i < uvlen x} -> a<p>
assume Data.Vector.Unboxed.unsafeIndex :: forall a <p :: a -> Bool>. Unbox a => x:Vector (a<p>) -> {i:Nat | i < uvlen x} -> a<p>
assume Data.Vector.Unboxed.head        :: forall a <p :: a -> Bool>. Unbox a => {x:Vector (a<p>) | 0 < uvlen x} -> a<p>

assume Data.Vector.Unboxed.slice
    :: forall a <p :: a -> Bool>. Unbox a => from:Nat -> n:Nat -> {x:Vector (a<p>) | from + n <= uvlen x} -> {y:Vector (a<p>) | uvlen y == n}
assume Data.Vector.Unboxed.unsafeSlice
    :: forall a <p :: a -> Bool>. Unbox a => from:Nat -> n:Nat -> {x:Vector (a<p>) | from + n <= uvlen x} -> {y:Vector (a<p>) | uvlen y == n}

assume Data.Vector.Unboxed.replicate
    :: forall a <p :: a -> Bool>. Unbox a => n:Nat -> a<p> -> {x:Vector (a<p>) | uvlen x == n}
assume Data.Vector.Unboxed.fromList
    :: forall a <p :: a -> Bool>. Unbox a => xs:[a<p>] -> {x:Vector (a<p>) | uvlen x == len xs}
assume Data.Vector.Unboxed.enumFromN
    :: (Unbox a, Num a) => lo:a -> n:Nat -> {x:Vector {e:a | lo <= e && e < lo + n} | uvlen x == n}

assume Data.Vector.Unboxed.map
    :: forall a b <p :: a -> Bool, q :: b -> Bool>. (Unbox a, Unbox b) => (a<p> -> b<q>) -> x:Vector (a<p>) -> {y:Vector (b<q>) | uvlen y == uvlen x}
assume Data.Vector.Unboxed.imap
    :: forall a b <p :: a -> Bool, q :: b -> Bool>. (Unbox a, Unbox b) => (Nat -> a<p> -> b<q>) -> x:Vector (a<p>) -> {y:Vector (b<q>) | uvlen y == uvlen x}
assume Data.Vector.Unboxed.all
    :: forall a <p :: a -> Bool>. Unbox a => (a<p> -> Bool) -> Vector (a<p>) -> Bool
assume Data.Vector.Unboxed.prescanl'
    :: (Unbox a, Unbox b) => (a -> b -> a) -> a -> x:Vector b -> {y:Vector a | uvlen y == uvlen x}
assume Data.Vector.Unboxed.unsafeBackpermute
    :: forall a <p :: a -> Bool>. Unbox a => x:Vector (a<p>) -> is:Vector {i:Nat | i < uvlen x} -> {y:Vector (a<p>) | uvlen y == uvlen is}

qualif UvlenLt(v:int, x:Vector a)     { v < uvlen x }
qualif UvlenLe(v:int, x:Vector a)     { v <= uvlen x }
qualif UvlenSuccLt(v:int, x:Vector a) { v + 1 < uvlen x }
qualif UvlenEq(v:Vector a, x:Vector b) { uvlen v == uvlen x }
@-}
