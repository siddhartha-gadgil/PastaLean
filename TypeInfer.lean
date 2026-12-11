import TypeInfer.PyType
import TypeInfer.Annotation
import TypeInfer.Value
import TypeInfer.Emit
import TypeInfer.Rules
import TypeInfer.Solve

/-!
# TypeInfer — what type is this Python value?

A small, self-contained analysis: `PyType` (the lattice), `ofAnnotation` (read a Python annotation),
`ofValue` (read a literal's shape), and `toTypeSyntax?` (emit the Lean type).

It depends on `Lean.Json` and, in `Rules.lean`, on `Libraries.TypeBehaviour`/`Libraries.Behaviour` —
the Mathlib-free half of the library behaviour records. It imports no runtime and no `Libraries`
`Mapping`, so `PyGens` can import it without a cycle and the standalone `typeinfer` binary stays
Mathlib-free. See `TypeInfer/README.md`.
-/
