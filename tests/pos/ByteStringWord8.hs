-- | This module tests that the specs of 'Data.ByteString' tell what a 'Word8' is,
-- without an import of "Data.Word" here.
module ByteStringWord8 where

import qualified Data.ByteString as BS

{-@ twoBytes :: {b:BS.ByteString | 2 <= BS.bslen b} -> Int @-}
twoBytes :: BS.ByteString -> Int
twoBytes b = fromIntegral (BS.index b 0) + 256 * fromIntegral (BS.index b 1)
