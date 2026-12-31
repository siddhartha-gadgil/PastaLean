import PastaLean
import PastaLean.PyAPI.Bytes

open PastaLean

/-!
`str.encode` returns a `PyBytes`, so `len` counts bytes rather than code points, and `bytes.decode`
reads one back. Iteration, indexing, slicing, `in` and hashing are deliberately absent: a program
that needs one fails to elaborate instead of quietly answering about code points.
-/

namespace PALC.TestBytes

-- `len` counts bytes. The euro sign is three bytes of UTF-8 and the sharp s is two.
#guard pyLen (pyStringEncode (String.singleton (Char.ofNat 0x20ac))) == (3 : Int)
#guard pyLen (pyStringEncode (String.singleton (Char.ofNat 0xdf))) == (2 : Int)
#guard pyLen (pyStringEncode "abc") == (3 : Int)
#guard pyLen (pyStringEncode "") == (0 : Int)
-- Latin-1 holds the sharp s in one byte where UTF-8 needs two.
#guard pyLen (pyStringEncode (String.singleton (Char.ofNat 0xdf)) "latin-1") == (1 : Int)

-- A codec name is read case-insensitively, with `_` and `-` interchangeable, and the usual aliases.
#guard pyStringEncode "abc" "UTF-8" == pyStringEncode "abc" "utf_8"
#guard pyStringEncode "abc" "utf8" == pyStringEncode "abc" "utf-8"
#guard pyStringEncode "abc" "LATIN1" == pyStringEncode "abc" "latin-1"
#guard pyStringEncode "abc" "latin" == pyStringEncode "abc" "iso-8859-1"
#guard pyStringEncode "abc" "ASCII" == pyStringEncode "abc" "us-ascii"

-- Round trips.
#guard pyBytesDecode (pyStringEncode "abc") == "abc"
#guard pyBytesDecode (pyStringEncode (String.singleton (Char.ofNat 0x20ac))) == String.singleton (Char.ofNat 0x20ac)
#guard pyBytesDecode (pyStringEncode "abc" "ascii") "ascii" == "abc"
#guard pyBytesDecode (pyStringEncode (String.singleton (Char.ofNat 0xe9)) "latin-1") "latin-1"
  == String.singleton (Char.ofNat 0xe9)

-- `repr` of bytes, which is also what `print` shows.
#guard pyBytesRepr (pyStringEncode "abc") == "b'abc'"
#guard pyBytesRepr (pyStringEncode "") == "b''"
#guard pyBytesRepr (pyStringEncode (String.singleton (Char.ofNat 0x20ac))) == "b'\\xe2\\x82\\xac'"
#guard pyBytesRepr (pyStringEncode "a\tb") == "b'a\\tb'"
#guard pyBytesRepr (pyStringEncode "a\nb") == "b'a\\nb'"
#guard pyBytesRepr (pyStringEncode "'") == "b\"'\""
#guard pyBytesRepr (pyStringEncode "\\") == "b'\\\\'"
#guard PyPrintable.pyStringify (pyStringEncode "abc") == "b'abc'"

-- Equality is over the bytes, not the object.
#guard pyStringEncode "abc" == pyStringEncode "abc"
#guard (pyStringEncode "abc" == pyStringEncode "abd") == false

end PALC.TestBytes
