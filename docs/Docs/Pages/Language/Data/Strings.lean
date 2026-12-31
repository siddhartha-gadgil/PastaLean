import VersoManual
import PastaLean
import Libraries
import Docs.Shared

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PastaLean
open Site
open Std.Do

set_option linter.unusedVariables false
set_option verso.code.warnLineLength 500

namespace Docs.Pages.Language.Data.Strings

#doc (Manual) "Strings" =>
%%%
tag := "data-strings"
%%%

A Python `str` becomes Lean's `String`, indexed and iterated by codepoint rather than by byte,
with no separate character type on the Python side of the boundary.

# Example

```python
def shout(name: str) -> str:
    return name.upper() + "!"


def words(sentence: str) -> list[str]:
    return sentence.split(" ")


def letters(name: str) -> int:
    count = 0
    for ch in name:
        if ch != " ":
            count = count + 1
    return count
```

```lean
def shout := fun (name : String) ↦ PastaLean.pyStringUpper name +ₚ "!"

def words := fun (sentence : String) ↦ PastaLean.pyStringSplit sentence " "

def letters := fun (name : String) ↦
  Id.run
    (do
      let mut count : Int := (0 : Int)
      for ch in (PastaLean.pyIter name) do
        if h_1 : ch ≠ " " then
          count := count +ₚ (1 : Int)
      return count)

def letters'rn := fun (name : String) ↦
  Id.run
    (do
      let mut count : Int := (0 : Int)
      for ch in (PastaLean.pyIter name) do
        if h_1 : ch != " " then
          count := count +ₚ (1 : Int)
      return count)
```

The two twins differ in the comparison. The provable twin tests the proposition `ch ≠ " "` in a
dependent `if`, binding the hypothesis as `h_1` so a proof may use it; the runnable twin tests
the boolean `ch != " "`, which executes without a decidability instance in the way.

# What happens

## The method table

Methods are rewritten to runtime functions by `pythonMethodMap?` in `PastaLean/Attributes.lean`,
which is dispatch glue and holds no implementations.

```leanRaw
def pythonMethodMap? (attr : String) : Option Lean.Name :=
  match attr with
  -- String Only
  | "split"      => some ``pyStringSplit
  | "splitlines" => some ``pyStringSplitlines
  | "join"       => some ``pyStringJoin
  | "replace"    => some ``pyStringReplace
  | "strip"      => some ``pyStringStrip
  | "rfind"      => some ``pyStringRfind
  | "startswith" => some ``pyStringStartswith
  | "lower"      => some ``pyStringLower
  | "upper"      => some ``pyStringUpper
  -- `isdigit`/`isnumeric`/`isdecimal` coincide on ASCII digits.
  | "isdecimal"  => some ``pyIsDecimal
  | "isdigit"    => some ``pyIsDecimal
  | "isnumeric"  => some ``pyIsDecimal
  | "partition"  => some ``pyPartition
  | "removeprefix" => some ``pyStringRemovePrefix
  | "rjust"        => some ``pyStringRjust
  -- Common
  | "count"      => some ``pyCount
  | "find"       => some ``pyFind
  | "index"      => some ``pyIndex
  | _            => none
```

The functions themselves live in `PastaLean/PyAPI/Strings.lean`, which implements the case
predicates (`pyIsLower`, `pyIsUpper`, `pyIsAlpha`, `pyIsAlphanum`, `pyIsWhitespace`), the padding
family (`pyStringZfill`, `pyStringRjust`, `pyStringLjust`, `pyStringCenter`), the search family
(`pyStringFind`, `pyStringRfind`, `pyStringIndex`, each taking Python's optional `start` and
`stop` as defaulted arguments), and `pyStrFormat` for `str.format`.

Concatenation is the same `+ₚ` used for numbers, resolved by the instance
`PyHAdd String String String`. Repetition `s * n` is `PyHMul String Int String`, implemented as
`String.intercalate "" (List.replicate n.toNat s)` with a negative count giving `""` as in
CPython, and the symmetric `n * s` has its own instance since Python accepts the count on either
side.

## Indexing by codepoint

Indexing emits the bracket notation `s⦋i⦌`, which is notation for {name}`PastaLean.pyGetItem`.

```leanRaw
/-- Python-style indexing/slicing for strings. -/
def pyStringGetItem (s : String) (idx : Int) : Option Char :=
  let lst := s.toList
  let len := lst.length
  if len == 0 then
    none
  else
    let lenInt : Int := len
    let trueIdx := if idx < 0 then lenInt + idx else idx
    if trueIdx < 0 || trueIdx >= lenInt then
      none
    else
      lst[trueIdx.toNat]?

def pyStringGetItemStr (s : String) (idx : Int) : String :=
  match pyStringGetItem s idx with
  | some c => c.toString
  | none => pyPanic "IndexError: string index out of range"

instance : PyGetItem String Int String where
  getItem s i := pyStringGetItemStr s i
```

The instance returns a one-character `String` and counts a negative index from the end. Lean's
own `String` is indexed by byte position through `String.Pos`, which would make `s[i]` mean the
i-th byte; the runtime instead goes through `s.toList : List Char`, so `s[i]` is the i-th
codepoint as Python promises. An index outside the string raises: the `none` branch of
{name}`PastaLean.pyStringGetItemStr` is `pyPanic "IndexError: string index out of range"`. An
index raises where a slice clamps, which is the rule the page on slicing states.

Iterating a string works because {name}`PastaLean.pyIter` has a `PyIterable String String`
instance whose `toPyList` is `s.toList.map (·.toString)`. The loop therefore binds `ch` to a
`String`, and comparing it against the literal `" "` needs no conversion. For the same reason
`sorted(s)` yields a list of one-character strings, through the `PySort String String` instance,
and `needle in s` is a substring test through `PyContains String String`, which also covers the
single-character idiom `c in s`.

## Where the model departs from CPython

A `split` with no separator is not `split(" ")`. CPython collapses runs of whitespace and drops
leading and trailing empties, so `pyStringSplit` takes a sentinel default, and an explicitly
written separator takes the other path.

```leanRaw
/-- Sentinel default for `split()` with NO separator (Python `s.split()` / `s.split(None)`): splits on
runs of whitespace and drops empties. An EXPLICIT separator — even `" "` — splits on that literal and
keeps empties (`"a  b".split(" ") == ["a", "", "b"]`), which is different from `"a  b".split()`. The
sentinel is a control string no user would pass as a real separator. -/
def splitNoSepSentinel : String := "\x00\x00PASTA_SPLIT_WS\x00\x00"

def pyStringSplit : String → (sep : String := splitNoSepSentinel) → List String
  | s, sep =>
      if sep = splitNoSepSentinel then
        splitOnPyWhitespace s
      else
        if sep = "" then
          PastaLean.pyPanic "ValueError: empty separator"
        else
          s.splitOn sep
```

`find` answers `-1` for an absent substring and `index` raises `ValueError`, matching the pair
CPython draws. `str.encode` returns a `PyBytes`, whose `len` counts bytes rather than code points,
and `bytes.decode` reads one back; the UTF-8, ASCII and Latin-1 codecs are supported and any other
is a runtime error. `isdigit`, `isnumeric` and `isdecimal` are three separate predicates over the
Unicode character tables, so they answer the superscripts and the other non-ASCII numerals the way
CPython does.

# Why it is this way

Python has no character type. `s[0]` is a string of length one, and it is used interchangeably
with string literals, with `ord`, and with the string methods. A translation that produced
`Char` would be more faithful to Lean and less faithful to Python: every `s[i] == "x"` would
need a conversion inserted, and the inserted conversions would appear in every proof obligation
about string code.

Indexing by codepoint rather than byte is the same kind of choice. Lean's native byte indexing
is the efficient one, but it disagrees with Python on any text outside ASCII, and disagreeing
silently is the failure mode the project is built to avoid. Converting through `List Char` costs
a traversal per index. For the programs this subset targets that cost is acceptable; a wrong
answer is not.

Membership on strings carries a consequence of the same decision. `PyContains` fixes one element
type per container, so a `String` container's element type is `String`, and `x in s` is a
substring test for every `x`. The empty string is then a member of every string, which is what
CPython answers too.
