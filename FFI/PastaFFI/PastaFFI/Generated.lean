import PastaFFI.Export
import PastaFFI.Gen.Calc
import PastaFFI.Gen.Plain

/-! Written by `pastalean.ffi.load`. Edits are overwritten. -/

open PastaLean.FFI

#export_rn PastaLean.User.Root
#export_lean Plain.sumSquares Plain.spell Plain.divisorsOf Plain.gcd
