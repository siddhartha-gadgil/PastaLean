import PastaLean.PyAPI.PyPanic
import PastaLean.PyAPI.PyPrint
import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.Imports

namespace PastaLean

/-!
Python's `bytes`, as returned by `str.encode` and consumed by `bytes.decode`.

`PyBytes` is its own type over `ByteArray`, so that `len` counts bytes while `len` of a `str` still counts
code points. Only `len`, `decode`, equality and printing exist: iterating, indexing, slicing, `in` and
hashing are left out on purpose, so a program that needs one fails to elaborate instead of misbehaving.
-/

/-- A Python `bytes` value. -/
structure PyBytes where
  data : ByteArray

instance : Inhabited PyBytes := ⟨⟨ByteArray.empty⟩⟩

/-- The bytes as a list. -/
def PyBytes.toList (b : PyBytes) : List UInt8 :=
  (List.range b.data.size).map fun i => b.data.get! i

instance : BEq PyBytes := ⟨fun a b => a.toList == b.toList⟩

/-- `len(b)` is the number of bytes. -/
instance : PyLen PyBytes where
  pyLen b := (b.data.size : Int)

/-- A codec name as Python reads it: case-insensitive, with `_` and `-` interchangeable. -/
private def codecKey (encoding : String) : String :=
  String.ofList (encoding.toList.map fun c => if c == '_' then '-' else c.toLower)

/-- Python `str.encode(encoding)` for the UTF-8, ASCII and Latin-1 codecs. A character the codec cannot
represent, or any other codec, is a runtime error rather than wrong bytes. -/
def pyStringEncode (s : String) (encoding : String := "utf-8") : PyBytes :=
  match codecKey encoding with
  | "utf-8" | "utf8" | "u8" => ⟨s.toUTF8⟩
  | "ascii" | "us-ascii" | "646" =>
      if s.toList.any (fun c => c.val > 0x7F) then
        PastaLean.pyPanic "UnicodeEncodeError: 'ascii' codec can't encode character"
      else ⟨s.toUTF8⟩
  | "latin-1" | "latin1" | "iso-8859-1" | "iso8859-1" | "l1" =>
      if s.toList.any (fun c => c.val > 0xFF) then
        PastaLean.pyPanic "UnicodeEncodeError: 'latin-1' codec can't encode character"
      else ⟨s.toList.foldl (fun b c => b.push c.val.toUInt8) ByteArray.empty⟩
  | _ => PastaLean.pyPanic s!"LookupError: encoding not supported by this runtime: {encoding}"

/-- The text of UTF-8 bytes; bytes that are not valid UTF-8 are a runtime error. -/
private def utf8Text (b : PyBytes) : String :=
  match String.fromUTF8? b.data with
  | some s => s
  | none => PastaLean.pyPanic "UnicodeDecodeError: 'utf-8' codec can't decode bytes"

/-- Python `bytes.decode(encoding)` for the UTF-8, ASCII and Latin-1 codecs. Bytes the codec cannot read,
or any other codec, are a runtime error. -/
def pyBytesDecode (b : PyBytes) (encoding : String := "utf-8") : String :=
  match codecKey encoding with
  | "utf-8" | "utf8" | "u8" => utf8Text b
  | "ascii" | "us-ascii" | "646" =>
      if b.toList.any (fun u => u > 0x7F) then
        PastaLean.pyPanic "UnicodeDecodeError: 'ascii' codec can't decode bytes"
      else String.ofList (b.toList.map fun u => Char.ofNat u.toNat)
  | "latin-1" | "latin1" | "iso-8859-1" | "iso8859-1" | "l1" =>
      String.ofList (b.toList.map fun u => Char.ofNat u.toNat)
  | _ => PastaLean.pyPanic s!"LookupError: encoding not supported by this runtime: {encoding}"

private def hexDigitChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

/-- Python's `repr` of a bytes value: `b'...'`, double-quoted when the bytes hold a `'` and no `"`. The
backslash, the active quote, `\t`, `\n` and `\r` are escaped, and every other byte outside 0x20-0x7E is
`\xHH` in lowercase hex. -/
def pyBytesRepr (b : PyBytes) : String :=
  let bytes := b.toList
  let quote : UInt8 := if bytes.contains 0x27 && !bytes.contains 0x22 then 0x22 else 0x27
  let esc (u : UInt8) : String :=
    if u == 0x5C || u == quote then "\\" ++ String.singleton (Char.ofNat u.toNat)
    else if u == 0x09 then "\\t"
    else if u == 0x0A then "\\n"
    else if u == 0x0D then "\\r"
    else if u < 0x20 || u ≥ 0x7F then
      "\\x" ++ String.singleton (hexDigitChar (u.toNat / 16)) ++ String.singleton (hexDigitChar (u.toNat % 16))
    else String.singleton (Char.ofNat u.toNat)
  let q := String.singleton (Char.ofNat quote.toNat)
  "b" ++ q ++ String.join (bytes.map esc) ++ q

/-- `str(b)` and `repr(b)` of bytes are the same text, in a container as well as on their own. -/
instance : PyPrintable PyBytes where
  pyStringify := pyBytesRepr

end PastaLean
