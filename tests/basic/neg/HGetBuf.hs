{-@ LIQUID "--expect-error-containing=is not a subtype of the required typ" @-}
-- | Tests that the hGetBuf calls is rejected. It does not guarantee that
-- the buffer is large enough to receive the given amount of bytes.
module HGetBuf (main) where

import Data.Word (Word8)
import Foreign.ForeignPtr (ForeignPtr, withForeignPtr)
import Foreign.Marshal.Array (peekArray)
import Foreign.Marshal.Utils (fillBytes)
import GHC.ForeignPtr (mallocPlainForeignPtrBytes)
import System.IO (hGetBuf)
import System.IO (Handle, IOMode (ReadMode), withBinaryFile)

{-@ readHeader :: Handle -> ForeignPtrN Word8 4 -> Nat -> IO Nat @-}
readHeader :: Handle -> ForeignPtr Word8 -> Int -> IO Int
readHeader h fp n = withForeignPtr fp (\p -> hGetBuf h p n)

main :: IO ()
main = do
  hdr <- mallocPlainForeignPtrBytes 4 :: IO (ForeignPtr Word8)
  next <- mallocPlainForeignPtrBytes 16 :: IO (ForeignPtr Word8)
  withForeignPtr next (\q -> fillBytes q 0 16)
  got <- withBinaryFile "input.bin" ReadMode (\h -> readHeader h hdr 64)
  rest <- withForeignPtr next (peekArray 16)
  print got
  print rest
