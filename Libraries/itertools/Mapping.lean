import Libraries.itertools.ItertoolsDef
import Libraries.Mutator
import Libraries.Behaviour

namespace Libraries.itertools
open Libraries TypeInfer

/-- Map supported `itertools` members to the Lean runtime helpers they lower to. Members whose call
needs custom lowering — variadic (`chain`/`product`/`zip_longest`), a predicate/function argument
(`dropwhile`/`takewhile`/`filterfalse`/`starmap`), or `accumulate(initial=…)` — are handled in
`PyGens/Calls/SpecialCalls/Itertools.lean` instead and are intentionally absent here. -/
def itertoolsMembers : List (String × Lean.Name) :=
  [ ("accumulate", ``Libraries.itertools.pyAccumulate),
    ("pairwise", ``Libraries.itertools.pyPairwise),
    ("compress", ``Libraries.itertools.pyCompress),
    ("combinations", ``Libraries.itertools.pyCombinations),
    ("combinations_with_replacement", ``Libraries.itertools.pyCombinationsWithReplacement),
    ("permutations", ``Libraries.itertools.pyPermutations),
    ("groupby", ``Libraries.itertools.pyGroupby),
    ("batched", ``Libraries.itertools.pyBatched),
    ("tee", ``Libraries.itertools.pyTee),
    ("repeat", ``Libraries.itertools.pyRepeat),
    ("islice", ``Libraries.itertools.pyIslice)
  ]

/-- Lookup over `itertoolsMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonItertoolsMemberMap? (member : String) : Option Lean.Name := itertoolsMembers.lookup member

-- `itertoolsBehaviour?` (type-inference return shapes) moved to `Libraries/TypeBehaviour.lean`.

end Libraries.itertools
