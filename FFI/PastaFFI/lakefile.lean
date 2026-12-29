import Lake
open Lake DSL System

/-
Standalone from the root package: nothing in the root `lakefile.toml` requires this,
so PastaLean builds with no FFI toolchain present.
-/
package «pasta-ffi» where

require PastaLean from ".." / ".."

lean_lib PastaFFI where

/--
Link a module's whole import closure into one shared object.

Lake's per-library `:shared` facet cannot be used here: the root package's libraries
import each other's modules, so at library granularity the dependency graph has a cycle
(`PastaLean -> TypeInfer -> Libraries -> PastaLean`). Module imports stay acyclic, which
is why static linking never sees it. A flat link has no per-library step, so no cycle.

`linkInfoExport` is the flat object list for the closure, and `buildLeanSharedLibSync`
supplies the shared-runtime link flags — a `-shared` link cannot use the static Lean
runtime, whose thread-locals are not position-independent.
-/
module_facet sharedLib (mod) : FilePath := do
  let libFile := mod.irPath s!"pasta.{sharedLibExt}"
  let linksJob ← mod.linkInfoExport.fetch
  linksJob.mapM fun info => do
    let leanDynlibs ← getLeanSharedDynlibs
    let libs ← mkLinkOrder (info.libs ++ leanDynlibs)
    -- `$ORIGIN` finds a bundled Lean runtime beside the .so; the toolchain's own lib
    -- dir is what makes the .so loadable in-tree, without bundling anything.
    let lean ← getLeanInstall
    let rpaths := #["-Wl,-rpath,$ORIGIN", s!"-Wl,-rpath,{lean.leanLibDir}"]
    -- Without this the linker arguments are outside the build trace, so changing
    -- them silently reuses the previous .so.
    addPureTrace rpaths "rpaths"
    let args := info.args ++ rpaths
    let lib ← buildLeanSharedLibSync "pasta" libFile info.objs libs args (linkDeps := true)
    return lib.path
