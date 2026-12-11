import PastaLean.Imports

namespace PastaLean

@[never_extract, noinline]
unsafe def pyAbortImpl {α : Type} [Inhabited α] (msg : String) : α :=
  unsafeBaseIO do
    let _ ← (IO.eprintln msg).toBaseIO
    match (← (IO.Process.exit 1 : IO α).toBaseIO) with
    | .ok a => pure a
    | .error _ => pure default

/-- Ends the program like an uncaught Python exception: `msg` goes to stderr, exit status 1.
For when Python succeeds but no Lean value can hold the answer. Logically it is `default`. -/
@[never_extract, implemented_by pyAbortImpl]
def pyAbort {α : Type} [Inhabited α] (_msg : String) : α := default

end PastaLean
