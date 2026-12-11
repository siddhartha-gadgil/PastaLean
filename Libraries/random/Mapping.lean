import Libraries.random.RandomDef
import Libraries.random.RandomProof

namespace Libraries.random

/-- Map supported `random` members to the Lean runtime helpers they lower to. Every one is `IO`
(the generator is global mutable state), so codegen must treat these calls as effectful — see the
`random` case in `annotate_io_effects` (`src/transpile/driver.py`). -/
def randomMembers : List (String × Lean.Name) :=
  [ ("seed", ``Libraries.random.pyRandomSeed),
    ("random", ``Libraries.random.pyRandomRandom),
    ("randint", ``Libraries.random.pyRandomRandint),
    ("randrange", ``Libraries.random.pyRandomRandrange),
    ("choice", ``Libraries.random.pyRandomChoice),
    ("shuffle", ``Libraries.random.pyRandomShuffle),
    ("sample", ``Libraries.random.pyRandomSample),
    ("uniform", ``Libraries.random.pyRandomUniform)
  ]

/-- Lookup over `randomMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonRandomMemberMap? (member : String) : Option Lean.Name := randomMembers.lookup member

/-- Proof-mode (`PyProofM`) twins of the `random` members, selected in exact mode (see
`pythonLibraryMapProof?`). Keep in lockstep with `pythonRandomMemberMap?`. -/
def pythonRandomMemberMapProof? (member : String) : Option Lean.Name :=
  match member with
  | "seed"      => some ``Libraries.random.pyRandomSeedProof
  | "random"    => some ``Libraries.random.pyRandomRandomProof
  | "randint"   => some ``Libraries.random.pyRandomRandintProof
  | "randrange" => some ``Libraries.random.pyRandomRandrangeProof
  | "choice"    => some ``Libraries.random.pyRandomChoiceProof
  | "shuffle"   => some ``Libraries.random.pyRandomShuffleProof
  | "sample"    => some ``Libraries.random.pyRandomSampleProof
  | "uniform"   => some ``Libraries.random.pyRandomUniformProof
  | _ => none

end Libraries.random
