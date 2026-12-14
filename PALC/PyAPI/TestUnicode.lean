import PastaLean.PyAPI.UnicodeProps
import PastaLean.PyAPI.Strings

open PastaLean

private def ch (n : Nat) : Char := Char.ofNat n

/-- The string of the given code points. -/
private def ustr (ns : List Nat) : String := String.ofList (ns.map Char.ofNat)

private def asciiChars : List Char := (List.range 128).map Char.ofNat

/-- Every range is well formed, and each starts after the previous one ends. -/
private def rangesAscend (t : Array (UInt32 × UInt32)) : Bool :=
  t.toList.all (fun r => r.1 ≤ r.2) && (t.toList.zip (t.toList.drop 1)).all (fun p => p.1.2 < p.2.1)

-- Decoding the generated format, on tables written by hand.
#guard (UnicodeProps.decodeRanges "").toList == []
#guard (UnicodeProps.decodeRanges ("000041" ++ "00005a" ++ "000061" ++ "000063")).toList ==
  [((0x41 : UInt32), (0x5A : UInt32)), (0x61, 0x63)]
#guard (UnicodeProps.decodeRuns ("000660" ++ "000669" ++ "00" ++ "00ff10" ++ "00ff19" ++ "00")).toList ==
  [((0x660 : UInt32), (0x669 : UInt32), (0 : UInt32)), (0xFF10, 0xFF19, 0)]
#guard (UnicodeProps.decodeMap ("0000df" ++ "2" ++ "000053" ++ "000053" ++
    "000130" ++ "2" ++ "000069" ++ "000307" ++ "0001c6" ++ "1" ++ "0001c5")).toList ==
  [((0xDF : UInt32), [ch 0x53, ch 0x53]), (0x130, [ch 0x69, ch 0x307]), (0x1C6, [ch 0x1C5])]

private def smallTable : Array (UInt32 × UInt32) :=
  UnicodeProps.decodeRanges ("000041" ++ "00005a" ++ "000061" ++ "000063")

-- The binary search finds the first and last character of a range, and nothing outside one.
#guard UnicodeProps.inRanges smallTable (ch 0x41)
#guard UnicodeProps.inRanges smallTable (ch 0x5A)
#guard UnicodeProps.inRanges smallTable (ch 0x61)
#guard UnicodeProps.inRanges smallTable (ch 0x62)
#guard UnicodeProps.inRanges smallTable (ch 0x63)
#guard !(UnicodeProps.inRanges smallTable (ch 0x40))
#guard !(UnicodeProps.inRanges smallTable (ch 0x5B))
#guard !(UnicodeProps.inRanges smallTable (ch 0x60))
#guard !(UnicodeProps.inRanges smallTable (ch 0x64))
#guard !(UnicodeProps.inRanges (UnicodeProps.decodeRanges "") (ch 0x41))

-- Each decoded table has the number of entries the generator wrote.
#guard UnicodeProps.alphaTable.size == UnicodeTables.alphaRangesCount
#guard UnicodeProps.decimalTable.size == UnicodeTables.decimalRunsCount
#guard UnicodeProps.digitExtraTable.size == UnicodeTables.digitExtraRangesCount
#guard UnicodeProps.numericExtraTable.size == UnicodeTables.numericExtraRangesCount
#guard UnicodeProps.lowerTable.size == UnicodeTables.lowerRangesCount
#guard UnicodeProps.upperTable.size == UnicodeTables.upperRangesCount
#guard UnicodeProps.titleTable.size == UnicodeTables.titleRangesCount
#guard UnicodeProps.casedTable.size == UnicodeTables.casedRangesCount
#guard UnicodeProps.caseIgnorableTable.size == UnicodeTables.caseIgnorableRangesCount
#guard UnicodeProps.printableTable.size == UnicodeTables.printableRangesCount
#guard UnicodeProps.spaceTable.size == UnicodeTables.spaceRangesCount
#guard UnicodeProps.idStartTable.size == UnicodeTables.idStartRangesCount
#guard UnicodeProps.idContinueTable.size == UnicodeTables.idContinueRangesCount
#guard UnicodeProps.lowerMapTable.size == UnicodeTables.lowerMapCount
#guard UnicodeProps.upperMapTable.size == UnicodeTables.upperMapCount
#guard UnicodeProps.titleMapTable.size == UnicodeTables.titleMapCount
#guard UnicodeProps.foldMapTable.size == UnicodeTables.foldMapCount

-- The entries are in order, which the binary search relies on.
#guard rangesAscend UnicodeProps.alphaTable
#guard rangesAscend (UnicodeProps.decimalTable.map fun r => (r.1, r.2.1))
#guard rangesAscend UnicodeProps.digitExtraTable
#guard rangesAscend UnicodeProps.numericExtraTable
#guard rangesAscend UnicodeProps.lowerTable
#guard rangesAscend UnicodeProps.upperTable
#guard rangesAscend UnicodeProps.titleTable
#guard rangesAscend UnicodeProps.casedTable
#guard rangesAscend UnicodeProps.caseIgnorableTable
#guard rangesAscend UnicodeProps.printableTable
#guard rangesAscend UnicodeProps.spaceTable
#guard rangesAscend UnicodeProps.idStartTable
#guard rangesAscend UnicodeProps.idContinueTable
#guard rangesAscend (UnicodeProps.lowerMapTable.map fun e => (e.1, e.1))
#guard rangesAscend (UnicodeProps.upperMapTable.map fun e => (e.1, e.1))
#guard rangesAscend (UnicodeProps.titleMapTable.map fun e => (e.1, e.1))
#guard rangesAscend (UnicodeProps.foldMapTable.map fun e => (e.1, e.1))

-- The tables agree with the core functions that answer for ASCII, which most queries try first.
-- The case-ignorable, space, printable and identifier queries have no ASCII branch and are not compared here.
#guard asciiChars.all fun c => UnicodeProps.inRanges UnicodeProps.alphaTable c == c.isAlpha
#guard asciiChars.all fun c =>
  UnicodeProps.decimalValue? c == (if c.isDigit then some (c.toNat - 48) else none)
#guard asciiChars.all fun c => !(UnicodeProps.inRanges UnicodeProps.digitExtraTable c)
#guard asciiChars.all fun c => !(UnicodeProps.inRanges UnicodeProps.numericExtraTable c)
#guard asciiChars.all fun c => UnicodeProps.inRanges UnicodeProps.lowerTable c == c.isLower
#guard asciiChars.all fun c => UnicodeProps.inRanges UnicodeProps.upperTable c == c.isUpper
#guard asciiChars.all fun c => !(UnicodeProps.inRanges UnicodeProps.titleTable c)
#guard asciiChars.all fun c => UnicodeProps.inRanges UnicodeProps.casedTable c == c.isAlpha
#guard asciiChars.all fun c =>
  (UnicodeProps.lookupChars UnicodeProps.lowerMapTable c).getD [c] == [c.toLower]
#guard asciiChars.all fun c =>
  (UnicodeProps.lookupChars UnicodeProps.upperMapTable c).getD [c] == [c.toUpper]
#guard asciiChars.all fun c =>
  (UnicodeProps.lookupChars UnicodeProps.titleMapTable c).getD [c] == [c.toUpper]
#guard asciiChars.all fun c =>
  (UnicodeProps.lookupChars UnicodeProps.foldMapTable c).getD [c] == [c.toLower]

-- Letters and digits beyond ASCII.
#guard pyCharIsAlpha (ch 0xE9)
#guard pyCharIsAlpha (ch 0x4E2D)
#guard pyCharIsAlpha (ch 0x5D0)
#guard !(pyCharIsAlpha (ch 0xB2))
#guard !(pyCharIsAlpha (ch 0x663))
#guard !(pyCharIsAlpha (ch 0x20))
#guard pyCharDecimalVal? (ch 0x35) == some 5
#guard pyCharDecimalVal? (ch 0x663) == some 3
#guard pyCharDecimalVal? (ch 0xFF19) == some 9
#guard pyCharDecimalVal? (ch 0x1D7CF) == some 1
#guard pyCharDecimalVal? (ch 0x1D7D8) == some 0
#guard pyCharDecimalVal? (ch 0xB2) == none
#guard pyCharDecimalVal? (ch 0x41) == none
#guard pyCharIsDecimal (ch 0x663)
#guard !(pyCharIsDecimal (ch 0xB2))
#guard pyCharIsDigit (ch 0x663)
#guard pyCharIsDigit (ch 0xB2)
#guard !(pyCharIsDigit (ch 0xBD))
#guard pyCharIsNumeric (ch 0xB2)
#guard pyCharIsNumeric (ch 0xBD)
#guard pyCharIsNumeric (ch 0x2160)
#guard !(pyCharIsDigit (ch 0x2160))
#guard !(pyCharIsNumeric (ch 0x41))
#guard pyCharIsAlnum (ch 0xE9)
#guard pyCharIsAlnum (ch 0x663)
#guard pyCharIsAlnum (ch 0xBD)
#guard !(pyCharIsAlnum (ch 0xA0))

-- Case properties.
#guard pyCharIsLower (ch 0xDF)
#guard pyCharIsUpper (ch 0xC9)
#guard !(pyCharIsLower (ch 0xC9))
#guard !(pyCharIsUpper (ch 0xDF))
#guard pyCharIsTitle (ch 0x1C5)
#guard !(pyCharIsLower (ch 0x1C5))
#guard !(pyCharIsUpper (ch 0x1C5))
#guard !(pyCharIsTitle (ch 0x41))
#guard pyCharIsCased (ch 0x3A3)
#guard pyCharIsCased (ch 0x61)
#guard pyCharIsCased (ch 0x1C5)
#guard !(pyCharIsCased (ch 0x31))
#guard !(pyCharIsCased (ch 0x4E2D))
#guard pyCharIsCaseIgnorable (ch 0x300)
#guard pyCharIsCaseIgnorable (ch 0xAD)
#guard !(pyCharIsCaseIgnorable (ch 0x61))
-- U+0345 is both cased and case-ignorable, so each table has to hold the whole property.
#guard pyCharIsCased (ch 0x345)
#guard pyCharIsCaseIgnorable (ch 0x345)

-- Space, printable and identifier characters.
#guard pyCharIsSpace (ch 0x20)
#guard pyCharIsSpace (ch 0x1C)
#guard pyCharIsSpace (ch 0x85)
#guard pyCharIsSpace (ch 0xA0)
#guard pyCharIsSpace (ch 0x3000)
#guard !(pyCharIsSpace (ch 0x200B))
#guard !(pyCharIsSpace (ch 0x61))
#guard pyCharIsPrintable (ch 0x20)
#guard pyCharIsPrintable (ch 0xE9)
#guard !(pyCharIsPrintable (ch 0xA0))
#guard !(pyCharIsPrintable (ch 0xAD))
#guard !(pyCharIsPrintable (ch 0x7F))
#guard !(pyCharIsPrintable (ch 0xE000))
#guard pyCharIsIdStart (ch 0x5F)
#guard pyCharIsIdStart (ch 0x4E2D)
#guard !(pyCharIsIdStart (ch 0x30))
#guard !(pyCharIsIdStart (ch 0xB7))
#guard !(pyCharIsIdStart (ch 0x24))
#guard pyCharIsIdContinue (ch 0x30)
#guard pyCharIsIdContinue (ch 0xB7)
#guard pyCharIsIdContinue (ch 0x300)
#guard !(pyCharIsIdContinue (ch 0xAD))
#guard !(pyCharIsIdContinue (ch 0x24))

-- Case mappings: one character can map to several, and most characters map to themselves.
#guard pyCharLower (ch 0x130) == String.ofList [ch 0x69, ch 0x307]
#guard pyCharLower (ch 0x3A3) == String.singleton (ch 0x3C3)
#guard pyCharLower (ch 0xC9) == String.singleton (ch 0xE9)
#guard pyCharLower (ch 0x4E2D) == String.singleton (ch 0x4E2D)
#guard pyCharUpper (ch 0xDF) == "SS"
#guard pyCharUpper (ch 0xFB03) == "FFI"
#guard pyCharUpper (ch 0xE9) == String.singleton (ch 0xC9)
#guard pyCharTitle (ch 0x1C6) == String.singleton (ch 0x1C5)
#guard pyCharTitle (ch 0xDF) == "Ss"
#guard pyCharFold (ch 0xDF) == "ss"
#guard pyCharFold (ch 0x3C2) == String.singleton (ch 0x3C3)
#guard pyCharLower 'A' == "a"
#guard pyCharUpper 'z' == "Z"
#guard pyCharTitle 'q' == "Q"
#guard pyCharFold 'Q' == "q"
#guard pyCharLower '7' == "7"

-- `lower`, `upper` and `casefold` of whole strings: non-ASCII letters map, and one character can become several.
#guard pyStringLower "MiXeD" == "mixed"
#guard pyStringLower (ustr [0xC9, 0x391]) == ustr [0xE9, 0x3B1]
#guard pyStringLower (ustr [0x130]) == ustr [0x69, 0x307]
#guard pyStringUpper "MiXeD" == "MIXED"
#guard pyStringUpper (ustr [0xE9, 0x3B1]) == ustr [0xC9, 0x391]
#guard pyStringUpper (ustr [0xDF]) == "SS"
#guard pyStringUpper (ustr [0xFB03]) == "FFI"
#guard pyStringUpper (ustr [0x3C2]) == ustr [0x3A3]
#guard pyStringUpper "" == ""
#guard pyStringCasefold "MiXeD" == "mixed"
#guard pyStringCasefold (ustr [0xDF]) == "ss"
#guard pyStringCasefold (ustr [0x3A3, 0x3C2]) == ustr [0x3C3, 0x3C3]

-- A capital sigma lowercases to a final sigma after a cased letter when no cased letter follows, skipping
-- case-ignorable characters (U+0301 is one) on both sides, and to an ordinary sigma otherwise.
#guard pyStringLower (ustr [0x3A3]) == ustr [0x3C3]
#guard pyStringLower (ustr [0x391, 0x3A3]) == ustr [0x3B1, 0x3C2]
#guard pyStringLower (ustr [0x391, 0x3A3, 0x391]) == ustr [0x3B1, 0x3C3, 0x3B1]
#guard pyStringLower (ustr [0x391, 0x3A3, 0x301]) == ustr [0x3B1, 0x3C2, 0x301]
#guard pyStringLower (ustr [0x391, 0x301, 0x3A3]) == ustr [0x3B1, 0x301, 0x3C2]
#guard pyStringLower (ustr [0x3A3, 0x3A3]) == ustr [0x3C3, 0x3C2]
#guard pyStringLower (ustr [0x20, 0x3A3]) == ustr [0x20, 0x3C3]

-- `capitalize` titlecases the first character and lowercases the rest, and `title` capitalizes each word.
#guard pyStringCapitalize "hELLO" == "Hello"
#guard pyStringCapitalize "" == ""
#guard pyStringCapitalize (ustr [0x1C6]) == ustr [0x1C5]
#guard pyStringCapitalize (ustr [0xDF]) == "Ss"
#guard pyStringCapitalize (ustr [0x3B1, 0x3A3]) == ustr [0x391, 0x3C2]
#guard pyStringTitle "o'neil" == "O'Neil"
#guard pyStringTitle "" == ""
#guard pyStringTitle (ustr [0x1C6, 0x1C6]) == ustr [0x1C5, 0x1C6]
#guard pyStringTitle (ustr [0x391, 0x3A3]) == ustr [0x391, 0x3C2]

-- `swapcase` leaves titlecase letters alone and maps through the same final-sigma rule as `lower`.
#guard pyStringSwapcase "Hello World" == "hELLO wORLD"
#guard pyStringSwapcase (ustr [0xDF]) == "SS"
#guard pyStringSwapcase (ustr [0x1C5]) == ustr [0x1C5]
#guard pyStringSwapcase (ustr [0x391, 0x3A3]) == ustr [0x3B1, 0x3C2]

-- Character classes of whole strings; each is false on the empty string.
#guard pyIsAlpha (ustr [0xE9, 0x4E2D])
#guard !(pyIsAlpha (ustr [0xE9, 0x31]))
#guard !(pyIsAlpha "")
#guard pyIsDecimal (ustr [0x663, 0x664])
#guard !(pyIsDecimal (ustr [0xB2]))
#guard !(pyIsDecimal "")
#guard pyIsDigit (ustr [0xB2])
#guard pyIsDigit (ustr [0x663])
#guard !(pyIsDigit (ustr [0xBD]))
#guard pyIsNumeric (ustr [0xBD])
#guard pyIsNumeric (ustr [0x2160])
#guard !(pyIsNumeric "")
#guard pyIsAlphanum (ustr [0xE9, 0x663])
#guard !(pyIsAlphanum (ustr [0xE9, 0x20]))
#guard pyIsLower (ustr [0xDF, 0xE9])
#guard pyIsLower (ustr [0xE9, 0x31])
#guard !(pyIsLower (ustr [0xDF, 0xC9]))
#guard !(pyIsLower (ustr [0x1C5]))
#guard !(pyIsLower (ustr [0x61, 0x1C5]))
#guard pyIsUpper (ustr [0xC9, 0x31])
#guard !(pyIsUpper (ustr [0xC9, 0xE9]))
#guard !(pyIsUpper (ustr [0x1C5]))
#guard !(pyIsUpper (ustr [0x41, 0x1C5]))

-- ASCII answers are the ones the runtime always gave.
#guard pyIsLower "abc"
#guard pyIsLower "abc 123"
#guard !(pyIsLower "")
#guard !(pyIsLower "123")
#guard !(pyIsLower "aBc")
#guard pyIsUpper "ABC1"
#guard !(pyIsUpper "")
#guard !(pyIsUpper "aBC")
#guard pyIsAlpha "abcXYZ"
#guard !(pyIsAlpha "ab1")
#guard pyIsDecimal "0123456789"
#guard pyIsDigit "42"
#guard pyIsNumeric "42"
#guard pyIsAlphanum "ab12"
#guard !(pyIsAlphanum "ab 12")

-- `isidentifier`: a start character, then continue characters. Keywords count, the empty string does not.
#guard pyIsIdentifier "x1_"
#guard pyIsIdentifier "_"
#guard pyIsIdentifier "if"
#guard !(pyIsIdentifier "1x")
#guard !(pyIsIdentifier "")
#guard !(pyIsIdentifier "a b")
#guard !(pyIsIdentifier "a-b")
#guard pyIsIdentifier (ustr [0x4E2D])
#guard pyIsIdentifier (ustr [0x78, 0xB7])
#guard !(pyIsIdentifier (ustr [0xB7]))
#guard pyIsIdentifier (ustr [0x78, 0x663])
#guard !(pyIsIdentifier (ustr [0x663]))
#guard pyIsIdentifier (ustr [0x78, 0x300])
#guard !(pyIsIdentifier (ustr [0x78, 0xAD]))
#guard !(pyIsIdentifier (ustr [0x78, 0x24]))

-- `isprintable` is true on the empty string, unlike the other predicates.
#guard pyIsPrintable ""
#guard pyIsPrintable "ab c"
#guard !(pyIsPrintable "a\tb")
#guard !(pyIsPrintable (ustr [0xA0]))
#guard pyIsPrintable (ustr [0xB2])
#guard pyIsPrintable (ustr [0x4E2D, 0xE9])
#guard !(pyIsPrintable (ustr [0x61, 0xAD]))
#guard !(pyIsPrintable (ustr [0x200B]))
#guard !(pyIsPrintable (ustr [0xE000]))
