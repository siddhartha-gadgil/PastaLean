import Lean

/-!
# Simp sets for the type-lattice join

`register_simp_attr` cannot be used in the module that applies the attribute, so the two sets
`TypeInfer.Theorem.Associativity` dispatches with are declared here.

* `joinPlain` — closed forms for every pair of non-`opt`, non-`none` constructors.
* `joinLat` — the `Optional` algebra: the `opt`/`none` rungs expressed through `optWrap`.

A registered set is built once at import. An inline `simp only [l₁, …, lₙ]` is rebuilt at every
call site, and over a constructor-triple split that rebuilding costs an order of magnitude more
than the rewriting itself.
-/

register_simp_attr joinPlain

register_simp_attr joinLat
