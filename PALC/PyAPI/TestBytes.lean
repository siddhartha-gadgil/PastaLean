import PastaLean.PyAPI.Bytes

open PastaLean

private def euro : String := String.singleton (Char.ofNat 0x20AC)
private def eAcute : String := String.singleton (Char.ofNat 0xE9)
private def sample : String := String.ofList [Char.ofNat 0x68, Char.ofNat 0xE9, Char.ofNat 0x20AC, Char.ofNat 0x1F600]

-- `len` of encoded text counts bytes, while `len` of the text itself still counts code points.
#guard pyLen (pyStringEncode "abc") == 3
#guard pyLen (pyStringEncode "") == 0
#guard pyLen (pyStringEncode euro) == 3
#guard pyLen (pyStringEncode (String.singleton (Char.ofNat 0x1F600))) == 4
#guard pyLen (pyStringEncode (eAcute ++ eAcute)) == 4
#guard pyLen (pyStringEncode sample) == 10
#guard pyLen euro == 1

-- The ASCII and Latin-1 codecs give one byte per character; codec names are read the way Python reads them.
#guard pyLen (pyStringEncode "abc" "ascii") == 3
#guard pyLen (pyStringEncode eAcute "latin-1") == 1
#guard pyLen (pyStringEncode eAcute "ISO_8859_1") == 1
#guard pyLen (pyStringEncode eAcute "latin") == 1
#guard pyLen (pyStringEncode eAcute "UTF_8") == 2

-- `decode` undoes `encode`.
#guard pyBytesDecode (pyStringEncode sample) == sample
#guard pyBytesDecode (pyStringEncode sample "utf8") "UTF-8" == sample
#guard pyBytesDecode (pyStringEncode eAcute "latin-1") "latin-1" == eAcute
#guard pyBytesDecode (pyStringEncode eAcute "latin-1") "latin" == eAcute
#guard pyBytesDecode (pyStringEncode "abc" "ascii") "ascii" == "abc"

-- A character a codec cannot hold, bytes a codec cannot read and an unknown codec are runtime errors
-- (`pyPanic`, so the logical value is the empty bytes or string), never wrong bytes.
#guard pyLen (pyStringEncode eAcute "ascii") == 0
#guard pyLen (pyStringEncode euro "latin-1") == 0
#guard pyLen (pyStringEncode "abc" "utf-32") == 0
#guard pyBytesDecode (pyStringEncode eAcute "latin-1") == ""

-- Equality compares the bytes.
#guard pyStringEncode "ab" == pyStringEncode "ab"
#guard !(pyStringEncode "ab" == pyStringEncode "ac")

-- `str(b)` and `repr(b)` are Python's bytes repr: the b prefix, `'` unless the bytes hold a `'` and no `"`,
-- backslash escapes for the quote, the backslash, tab, newline and carriage return, `\xHH` for the rest.
#guard PyPrintable.pyStringify (pyStringEncode "ab") == "b'ab'"
#guard PyPrintable.pyStringify (pyStringEncode "") == "b''"
#guard PyPrintable.pyStringify (pyStringEncode eAcute) == "b'\\xc3\\xa9'"
#guard PyPrintable.pyStringify (pyStringEncode "a'b") == "b\"a'b\""
#guard PyPrintable.pyStringify (pyStringEncode "a\"b") == "b'a\"b'"
#guard PyPrintable.pyStringify (pyStringEncode "a'\"b") == "b'a\\'\"b'"
#guard PyPrintable.pyStringify (pyStringEncode "\t\n\r") == "b'\\t\\n\\r'"
#guard PyPrintable.pyStringify (pyStringEncode "a\\b") == "b'a\\\\b'"
#guard PyPrintable.pyStringify (pyStringEncode (String.singleton (Char.ofNat 0x7F))) == "b'\\x7f'"
#guard PyPrintable.pyStringify (pyStringEncode (String.singleton (Char.ofNat 0x1F))) == "b'\\x1f'"
#guard PyPrintable.pyStringify [pyStringEncode "a", pyStringEncode "b"] == "[b'a', b'b']"
