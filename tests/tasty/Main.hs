module Main where

import Test.Tasty
import ErrorFilterReportTests
import RTypeOpTests

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Tests"
        (errorFilterReportTests ++ rTypeOpTests)
