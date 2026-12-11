import Libraries.string.StringDef

namespace Libraries.string

/-- Map supported `string` module members (constants) to their Lean runtime values. -/
def stringMembers : List (String × Lean.Name) :=
  [ ("ascii_lowercase", ``Libraries.string.pyStringAsciiLowercase),
    ("ascii_uppercase", ``Libraries.string.pyStringAsciiUppercase),
    ("ascii_letters", ``Libraries.string.pyStringAsciiLetters),
    ("digits", ``Libraries.string.pyStringDigits),
    ("hexdigits", ``Libraries.string.pyStringHexdigits),
    ("octdigits", ``Libraries.string.pyStringOctdigits),
    ("punctuation", ``Libraries.string.pyStringPunctuation),
    ("whitespace", ``Libraries.string.pyStringWhitespace),
    ("printable", ``Libraries.string.pyStringPrintable)
  ]

/-- Lookup over `stringMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonStringMemberMap? (member : String) : Option Lean.Name := stringMembers.lookup member

end Libraries.string
