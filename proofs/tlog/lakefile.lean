import Lake
open Lake DSL

/-!
Lean 4 model and proofs for the Merkle subtree math in `crates/tlog_core`.
No Mathlib, no Batteries: everything is built on Lean core.
-/

package tlog where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

@[default_target]
lean_lib Tlog where
