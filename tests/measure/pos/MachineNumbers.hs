{-# OPTIONS_GHC -O1 #-}

-- | With -O1, GHC unpacks strict fields, and the constructors of these types
-- carry an Int8#, a Char#, etc. This module tests that the logic gives them the
-- same sort and the same value as the boxed types.
module MachineNumbers where

import Data.Int (Int8, Int16, Int32, Int64)
import Data.Word (Word8, Word16, Word32, Word64)

data CellInt8 = CellInt8 !Int8 !Bool

{-@ measure getInt8 @-}
{-@ getInt8 :: c:CellInt8 -> {v:Int8 | v == getInt8 c} @-}
getInt8 :: CellInt8 -> Int8
getInt8 (CellInt8 x _) = x

{-@ nextInt8 :: c:CellInt8 -> {d:CellInt8 | getInt8 d == getInt8 c + 1} @-}
nextInt8 :: CellInt8 -> CellInt8
nextInt8 (CellInt8 x b) = CellInt8 (x + 1) b

data CellInt16 = CellInt16 !Int16 !Bool

{-@ measure getInt16 @-}
{-@ getInt16 :: c:CellInt16 -> {v:Int16 | v == getInt16 c} @-}
getInt16 :: CellInt16 -> Int16
getInt16 (CellInt16 x _) = x

{-@ nextInt16 :: c:CellInt16 -> {d:CellInt16 | getInt16 d == getInt16 c + 1} @-}
nextInt16 :: CellInt16 -> CellInt16
nextInt16 (CellInt16 x b) = CellInt16 (x + 1) b

data CellInt32 = CellInt32 !Int32 !Bool

{-@ measure getInt32 @-}
{-@ getInt32 :: c:CellInt32 -> {v:Int32 | v == getInt32 c} @-}
getInt32 :: CellInt32 -> Int32
getInt32 (CellInt32 x _) = x

{-@ nextInt32 :: c:CellInt32 -> {d:CellInt32 | getInt32 d == getInt32 c + 1} @-}
nextInt32 :: CellInt32 -> CellInt32
nextInt32 (CellInt32 x b) = CellInt32 (x + 1) b

data CellInt64 = CellInt64 !Int64 !Bool

{-@ measure getInt64 @-}
{-@ getInt64 :: c:CellInt64 -> {v:Int64 | v == getInt64 c} @-}
getInt64 :: CellInt64 -> Int64
getInt64 (CellInt64 x _) = x

{-@ nextInt64 :: c:CellInt64 -> {d:CellInt64 | getInt64 d == getInt64 c + 1} @-}
nextInt64 :: CellInt64 -> CellInt64
nextInt64 (CellInt64 x b) = CellInt64 (x + 1) b

data CellWord = CellWord !Word !Bool

{-@ measure getWord @-}
{-@ getWord :: c:CellWord -> {v:Word | v == getWord c} @-}
getWord :: CellWord -> Word
getWord (CellWord x _) = x

{-@ nextWord :: c:CellWord -> {d:CellWord | getWord d == getWord c + 1} @-}
nextWord :: CellWord -> CellWord
nextWord (CellWord x b) = CellWord (x + 1) b

data CellWord8 = CellWord8 !Word8 !Bool

{-@ measure getWord8 @-}
{-@ getWord8 :: c:CellWord8 -> {v:Word8 | v == getWord8 c} @-}
getWord8 :: CellWord8 -> Word8
getWord8 (CellWord8 x _) = x

{-@ nextWord8 :: c:CellWord8 -> {d:CellWord8 | getWord8 d == getWord8 c + 1} @-}
nextWord8 :: CellWord8 -> CellWord8
nextWord8 (CellWord8 x b) = CellWord8 (x + 1) b

data CellWord16 = CellWord16 !Word16 !Bool

{-@ measure getWord16 @-}
{-@ getWord16 :: c:CellWord16 -> {v:Word16 | v == getWord16 c} @-}
getWord16 :: CellWord16 -> Word16
getWord16 (CellWord16 x _) = x

{-@ nextWord16 :: c:CellWord16 -> {d:CellWord16 | getWord16 d == getWord16 c + 1} @-}
nextWord16 :: CellWord16 -> CellWord16
nextWord16 (CellWord16 x b) = CellWord16 (x + 1) b

data CellWord32 = CellWord32 !Word32 !Bool

{-@ measure getWord32 @-}
{-@ getWord32 :: c:CellWord32 -> {v:Word32 | v == getWord32 c} @-}
getWord32 :: CellWord32 -> Word32
getWord32 (CellWord32 x _) = x

{-@ nextWord32 :: c:CellWord32 -> {d:CellWord32 | getWord32 d == getWord32 c + 1} @-}
nextWord32 :: CellWord32 -> CellWord32
nextWord32 (CellWord32 x b) = CellWord32 (x + 1) b

data CellWord64 = CellWord64 !Word64 !Bool

{-@ measure getWord64 @-}
{-@ getWord64 :: c:CellWord64 -> {v:Word64 | v == getWord64 c} @-}
getWord64 :: CellWord64 -> Word64
getWord64 (CellWord64 x _) = x

{-@ nextWord64 :: c:CellWord64 -> {d:CellWord64 | getWord64 d == getWord64 c + 1} @-}
nextWord64 :: CellWord64 -> CellWord64
nextWord64 (CellWord64 x b) = CellWord64 (x + 1) b

data CellFloat = CellFloat !Float !Bool

{-@ measure getFloat @-}
{-@ getFloat :: c:CellFloat -> {v:Float | v == getFloat c} @-}
getFloat :: CellFloat -> Float
getFloat (CellFloat x _) = x

{-@ nextFloat :: c:CellFloat -> {d:CellFloat | getFloat d == getFloat c + 1} @-}
nextFloat :: CellFloat -> CellFloat
nextFloat (CellFloat x b) = CellFloat (x + 1) b

data CellChar = CellChar !Char !Bool

{-@ measure getChar' @-}
{-@ getChar' :: c:CellChar -> {v:Char | v == getChar' c} @-}
getChar' :: CellChar -> Char
getChar' (CellChar x _) = x

{-@ cellOf :: x:Char -> {c:CellChar | getChar' c == x} @-}
cellOf :: Char -> CellChar
cellOf x = CellChar x True
