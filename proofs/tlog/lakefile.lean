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

/-- Brute-force checks of every theorem statement on small inputs, with the
injective free-algebra hash. Not part of the proofs. Run `lake exe tlog-check`. -/
lean_exe «tlog-check» where
  root := `TlogCheck.Main

/-- The executable oracle for the differential test: the model's definitions,
instantiated with SHA-256 or SHA-384. Run `lake exe tlog-oracle --hash sha256`. -/
lean_exe «tlog-oracle» where
  root := `TlogOracle.Main

/-- The modules `tlog-oracle` imports. Lake builds only an executable's root
module, so the rest need a library. Not a default target. -/
lean_lib TlogOracle where
  roots := #[`TlogOracle.Sha2, `TlogOracle.Protocol, `TlogOracle.SelfTest]
