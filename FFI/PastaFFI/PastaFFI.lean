import PastaFFI.Generated

/-!
# The Python-facing entry point

The C symbols Python binds (`pasta_call`, `pasta_names`) are in `PastaFFI.Export`, and the program
being published is in `PastaFFI.Generated`, which `pastalean_ffi.load` writes. Nothing here has to
change when the program does.
-/
