import PastaFFI.Export

/-!
# The Python-facing module

`nerodia_ffi.load` overwrites this file: Nerodia refuses `@[py_module_fn]` on an imported
declaration, so the wrappers for a translated program have to be written into the module that
carries `py_module`. What is checked in is the default, which only proves the extension path
builds and loads.
-/

open scoped Nerodia
open PastaFFI

py_module "pastaffi"

/-- The sum of `a` and `b`, as a string. -/
@[py_module_fn "sum_as_string"]
def sumAsString (a b : Nat) : String :=
  toString (a + b)
