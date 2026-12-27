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

namespace Docs.Pages.Language.Effects.Io

#doc (Manual) "print and input" =>
%%%
tag := "effects-io"
%%%

Real reading and writing happen only in `main`; everywhere else input and output are a pure
state transformer on the provable twin and `IO` on the runnable one.

# Example

```python
def greeting(name: str) -> str:
    return "hello, " + name


if __name__ == "__main__":
    visitor = input()
    print(greeting(visitor))
    print(int(input()) + 1)
```

```lean
def greeting := fun (name : String) ↦ "hello, " +ₚ name
def greeting'rn := fun (name : String) ↦ "hello, " +ₚ name

def main : IO Unit := do
  let inputText ← IO.getStdin >>= fun h => h.readToEnd
  let inputStream : PastaLean.ProofMode.IOStream := PastaLean.ProofMode.IOStream.ofText inputText
  let initState : PastaLean.ProofMode.IOState := { input := inputStream, output := [] }
  let (result, finalState) :=
    (((do
          let mut visitor := (← PastaLean.ProofMode.pyInputProof "")
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (greeting visitor)]
          let _ ←
            PastaLean.ProofMode.pyPrintProof
                [pyPrintArg (PastaLean.pyInt (← PastaLean.ProofMode.pyInputProof "") +ₚ (1 : Int))]
          pure ()) :
        PastaLean.ProofMode.PyProofM Unit))
      initState
  let outputLines := finalState.output
  for line in outputLines do
    IO.print line
  match result with
  | .ok _ => pure ()
  | .error err => throw (IO.userError (toString err))

def main'rn : IO Unit := do
  let mut visitor := (← PastaLean.pyInputIO "")
  let _ ← pyPrintIO [pyPrintArg (greeting'rn visitor)]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyInt (← PastaLean.pyInputIO "") +ₚ (1 : Int))]
  pure ()
```

`greeting` is untouched by any of this. It reads a string and returns a string, and it is a bare
term that a proof can be stated about directly.

# What happens

A Lean program's entry point has type `IO Unit`, so a translated program needs an `IO` action
somewhere. PastaLean emits `def main : IO Unit` only when the Python source has a `main`
function or an `if __name__ == "__main__":` block. Bare top-level code is never wrapped
automatically.

The provable `main` does not scatter `IO` through the program body. It reads all of standard
input once, packs it into a {lean}`PastaLean.ProofMode.IOStream`, and builds an `IOState` record
whose fields are the remaining input and the output produced so far. The whole Python body is
then run as a value of type `PastaLean.ProofMode.PyProofM Unit` applied to that initial state.
`PyProofM` is `ExceptT PyException (StateM IOState)`: a pure state transformer with a throwing
path. What comes back is a result and a final state, and `main` prints the accumulated lines and
turns a raised exception into an `IO.userError`. Reading at the start and printing at the end
are the only genuine effects. In between, the program is a function from input text to output
lines.

Inside that body, `input()` lowers to {name}`PastaLean.ProofMode.pyInputProof` and `print()` to
{name}`PastaLean.ProofMode.pyPrintProof`, both of which act on the state. The runnable twin
`main'rn` is an ordinary `IO` `do` block over {name}`PastaLean.pyInputIO` and
{name}`PastaLean.pyPrintIO`. The runnable side does not confine those calls to `main`: any `'rn`
helper that prints or reads is itself typed `IO`, so the containment holds on the provable twin
alone.

```python
def announce(count: int) -> int:
    print("count", count)
    return count + 1
```

```lean
def announce : Int → PastaLean.ProofMode.PyProofM Int := fun (count : Int) ↦ do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg "count", pyPrintArg count]
  let p'_ret_1 := count +ₚ (1 : Int)
  return p'_ret_1

def announce'rn : Int → IO Int := fun (count : Int) ↦ do
  let _ ← pyPrintIO [pyPrintArg "count", pyPrintArg count]
  let p'_ret_1 := count +ₚ (1 : Int)
  return p'_ret_1
```

## The input stream

{lean}`PastaLean.ProofMode.IOStream` is a position `pos : Nat` together with a total function
`str : Nat → IOResult`, so the stream is defined at every index and a proof never has to case on
running out of data. An `IOResult` is a string or an `IOError`, and
{name}`PastaLean.ProofMode.IOStream.ofText` builds the stream by splitting the text on newlines,
dropping a trailing empty piece so a final newline ends the last line, and answering
`.error .EndOfFile` at every index past the last line. Reading is
`InputM.input`, which returns the element at `pos` and advances the position.

{lean}`PastaLean.ProofMode.IOState` holds that stream, the output lines produced so far, and a
`seed : Nat := 5489` carrying the proof-mode PRNG state, which is the same 64-bit linear
congruential generator the runnable `random` module uses, threaded purely through the state monad
so `random.*` stays provable.

The state is read through two stacked layers. `InputM` is `ExceptT IOError (StateM IOState)`, the
low-level layer whose errors are stream errors, and `PyProofM` is
`ExceptT PyException (StateM IOState)`, the layer generated code runs in. A `MonadLift` between
them converts a stream error into a Python exception through
{name}`PastaLean.ProofMode.IOError.toPyException`, so `EndOfFile` reaches a Python handler as
`EOFError: EOF when reading a line`. The runnable `pyInputIO` matches that: it reads one line,
trims the trailing whitespace, and throws `IO.userError "EOFError"` when the read comes back
empty, which happens only at end of input.

## How values are rendered

`print(...)` is lowered as one call carrying a `List PyPrintArg`, built by `buildPrintArgsList` in
`PastaLean/PyGens/Calls/CallEffects.lean`. Each argument becomes `pyPrintArg x`, which applies
`pyStringify` eagerly, so every argument elaborates at its own type before the
heterogeneous list is assembled. A `*iterable` argument becomes `List.map pyPrintArg` over it and
the pieces are concatenated. The rendering itself,
{name}`PastaLean.pyPrintArgsRendered`, joins the pieces with `sep`, default `" "`, and appends
`ending`, default `"\n"`.

`PyPrintable` carries a second method, `pyReprify`, for Python's `repr`: a container renders its
elements with `repr` while `print` applies `str` to its own arguments, so `print("a")` writes `a`
and `print(["a"])` writes `['a']`. Only `String` and `Char` distinguish the two;
{name}`PastaLean.pyReprString` is the string case, which picks single quotes, switches to double
when the text contains a `'` and no `"`, and escapes the backslash, the active quote and the usual
control characters.

## Inlining the await

An `input()` inside a larger expression is awaited at the position where the value is needed, so
the surrounding arithmetic stays as it was written. The lowering is `inlineEffectfulTerm` in
`PastaLean/PyGens/Calls/CallEffects.lean`, which rebuilds the expression and emits `(← action)` at
each effectful leaf; Lean's `do` elaborator then hoists each await to a bind before the enclosing
statement. The same function serves the exception monad and the proof-mode state monad, since the
awaits and the sequencing are identical in all of them, which is why no individual effect needs an
await site of its own. `hoistIOTerm`, in the same file, is the counterpart that binds each awaited
action to a `p'_inputN` name in the enclosing block and returns a term referring to it.

# Why it is this way

An `IO` action in Lean is opaque. Its result depends on the world outside the program, so
nothing can be proved about the value it produces. Every function that takes on `IO` is
therefore removed from the reach of proof, and the remedy is to keep the surface as small as the
program allows.

Modelling input as a state field rather than as a real read is what makes the shrinking
possible. A `PyProofM` value is a pure function of the initial `IOState`, so a claim about what
a program prints given a particular input is an ordinary mathematical claim about that function.
Only the shell around it, which fetches the real text and emits the real characters, has to live
in `IO`.

Inlining the await rather than letting the effect spread follows the same reasoning at the scale
of a single expression. In `int(input()) + 1` exactly one subterm needs the outside world.
Hoisting it to a preceding statement would be correct, but inlining keeps the expression in the
shape the Python had, and the addition remains the pure operation it was.
