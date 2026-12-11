# Lean proofs for the `tlog_core` subtree math

A Lean 4 model of the Merkle subtree math in `crates/tlog_core/src/lib.rs`
(rev `6e38b1c`), with machine-checked proofs against RFC 9162 §2.1.1 and
draft-ietf-plants-merkle-tree-certs-09 ("-09"), §4.1, §4.3.2–4.3.3, §4.4.1,
§4.4.3 and §4.5.1. The model also comes as an executable oracle, which
`crates/tlog_core/tests/lean_oracle.rs` runs against the Rust.

The project uses Lean core only: no Mathlib, no Batteries. The toolchain is
pinned in `lean-toolchain` (Lean 4.36.0).

## What the proofs say

The model follows the -09 text, not the Rust. Each procedure is
transliterated from the numbered prose of its section. The hash is a
parameter: `H : HashInput α → α` is `HASH` with RFC 9162 domain separation
(`leaf d` is `0x00 ‖ d`, `node l r` is `0x01 ‖ l ‖ r`), and `e : α` is
`HASH()`. Every theorem holds for every `α`, `H` and `e`.

- **Completeness** holds for any hash.
- **Soundness** (theorems 4 and 6) assumes `Function.Injective H`. Nothing
  is assumed about `e`.
- **Collision extraction** (theorem 10) is the form that means something for
  SHA-256 and SHA-384, which are not injective. If a verifier accepts a proof
  for the wrong hash, the theorem gives a computable function that returns
  two distinct `HashInput`s with equal hashes.

The completeness theorems are about the spec's proof generators
(`SUBTREE_PROOF`, `PATH`, `PROOF`), not about the Rust generators. The
differential test covers the Rust side by checking that every proof the Rust
generates verifies on both sides.

## Theorems

All statements are in `Tlog/Theorems.lean`. The proofs are in `Tlog/Proofs/`
and `Tlog/Lemmas/`. `Axioms.lean` prints the axioms of every theorem below,
and `scripts/check_axioms.sh` compares that output with
`scripts/axioms.expected`. "std" in the table means `propext`,
`Classical.choice` and `Quot.sound`. No theorem uses `sorryAx`,
`Lean.ofReduceBool` or a native-code axiom. Theorem 9 does not need
`bv_decide`; it uses core's `BitVec.clz` lemmas.

| # | Lean name | Spec | Rust | Axioms |
|---|---|---|---|---|
| 1 | `subtreeNew_spec` | -09 §4.1 | `Subtree::new` | std |
| 2 | `selectSubtrees_spec` | -09 §4.5.1 | `Subtree::split_interval` | std |
| 3 | `inclusion_complete` | -09 §4.3, §4.3.2 | `evaluate_subtree_inclusion_proof`, `verify_subtree_inclusion_proof` | std |
| 4 | `inclusion_sound` | -09 §4.3.2 | same | std |
| 4 | `inclusion_length` | -09 §4.3.2 | same | std |
| 4 | `evaluateInclusion_pre` | -09 §4.3.2 step 1 | same | std |
| 5 | `consistency_complete` | -09 §4.4.1, §4.4.3 | `verify_subtree_consistency_proof` | std |
| 6 | `consistency_sound` | -09 §4.4.3 | same | std |
| 6 | `consistency_length` | -09 §4.4.3 | same | std |
| 6 | `verifyConsistency_pre` | -09 §4.4.3 step 1 | same | std |
| 7 | `verifyInclusionProof_complete`, `verifyInclusionProof_sound` | -09 §4.3.3, RFC 9162 §2.1.3.2 | `verify_inclusion_proof` | std |
| 7 | `verifyConsistencyProof_complete`, `verifyConsistencyProof_sound` | -09 §4.4.3, RFC 9162 §2.1.4.2 | `verify_consistency_proof` | std |
| 7 | `rfcVerifyInclusion_eq` | RFC 9162 §2.1.3.2 | `verify_inclusion_proof` | `propext`, `Quot.sound` |
| 7 | `rfcVerifyConsistency_eq` | RFC 9162 §2.1.4.2, for `0 < m < n` | `verify_consistency_proof` | std |
| 7 | `rfcProof_eq` | -09 §4.4.1: `SUBTREE_PROOF(0, m) = PROOF(m)` | `consistency_proof` | std |
| 7 | `path_eq_subtreeProof` | -09 §4.4.1: `SUBTREE_PROOF(i, i+1) = PATH(i)` | `inclusion_proof` | std |
| 8 | `isNode_valid`, `isNode_iff`, `isNode_fringe` | -09 Appendix B.2 | (structure of subtrees) | std |
| 9 | `rustSubtreeNew_eq` | §4.1 on `u64` | `Subtree::new` (`BitVec 64` transliteration) | std |
| 9 | `rustSplitInterval_eq` | §4.5.1 on `u64` | `Subtree::split_interval` (`BitVec 64` transliteration) | std |
| 10 | `inclusionCollision` | -09 §4.3.2 | `evaluate_subtree_inclusion_proof` | std |
| 10 | `consistencyCollision` | -09 §4.4.3 | `verify_subtree_consistency_proof` | std |

The characterizations in `Tlog/Bits.lean` link the spec's English to its
computable definitions, such as "the smallest power of two ≥ n" for
`BIT_CEIL`. They are checked the same way:

- `bitCeil_spec`
- `largestPow2Lt_spec`
- `msbIndex_spec`
- `clearLowBits_spec`
- `highestZeroBelow_spec`

Theorem 9 is the only one about the Rust's arithmetic itself. Its
`BitVec 64` definitions in `Tlog/U64.lean` transliterate `lib.rs` line by
line, including the `size > 2^63` branch, `next_power_of_two` and `ilog2`.
The other theorems are about the spec's procedures on `Nat`. Only the
differential test ties those to the Rust.

## Layout

| Path | Contents |
|---|---|
| `Tlog/Bits.lean`, `MTH.lean`, `Subtree.lean`, `Inclusion.lean`, `Consistency.lean`, `Classic.lean`, `Structure.lean`, `U64.lean` | The model |
| `Tlog/Theorems.lean` | The headline statements |
| `Tlog/Proofs/`, `Tlog/Lemmas/` | The proofs |
| `TlogCheck/` | `lake exe tlog-check`: brute-force checks of every statement on small inputs, with an injective free-algebra hash. It is not part of the proofs; it checked the statements before they were proved. |
| `TlogOracle/` | `lake exe tlog-oracle`: the model with real SHA-256 and SHA-384, in pure Lean (FIPS 180-4) |
| `Axioms.lean`, `scripts/check_axioms.sh`, `scripts/axioms.expected` | The axiom check |

### How the consistency proofs work

The core of theorems 3 to 6 is in `Tlog/Proofs/Run.lean`. It shows that the
bottom-up bit-twiddling loop of -09 §4.4.3 computes the same thing as
`consEval`, a top-down evaluator that follows the recursion of
`SUBTREE_SUBPROOF` (`Tlog/Proofs/ConsEval.lean`). Inclusion (§4.3.2) is the
leaf case `[i, i+1)` of the same argument.

- Completeness follows by induction on the generator.
- Soundness follows from `consFind`, which walks the evaluator and returns the
  first pair of distinct inputs with equal hashes.

## Build

Install elan, which installs the pinned toolchain on first use. On macOS,
`brew install elan-init`; elsewhere, see
<https://github.com/leanprover/elan>.

```sh
cd proofs/tlog
lake build --wfail             # the model and proofs; a sorry or any warning fails
bash scripts/check_axioms.sh   # axioms of every headline theorem
lake exe tlog-check            # optional: 3,524,181 brute-force checks, ~14 s
lake exe tlog-oracle --self-test
```

Measured on an Apple-silicon laptop:

| Step | Time |
|---|---|
| Cold `lake build --wfail` (no `.lake/`, toolchain installed) | 6 s |
| Warm `lake build --wfail` | 0.4 s |
| `lake build tlog-oracle` after the proofs | 2.3 s |
| Oracle self-test (278,500 checks) | 10 s |

## Differential test

```sh
(cd proofs/tlog && lake build tlog-oracle)
export TLOG_LEAN_ORACLE=$PWD/proofs/tlog/.lake/build/bin/tlog-oracle
cargo test -p tlog_core --test lean_oracle -- --ignored --nocapture
cargo test -p tlog_core --features sha384 --test lean_oracle -- --ignored --nocapture
```

The test is `#[ignore]`d, so plain `cargo test` does not need Lean. It
spawns the oracle once and streams cases through it. The cases are
proptest-generated:

- `u64` edge values;
- trees of up to 4,100 leaves;
- honest proofs from the Rust generators;
- mutated proofs and arguments;
- random garbage.

It compares accept or reject, evaluated hashes, returned subtrees, and error
classes, never message text. Environment variables:

- `PROPTEST_CASES` sets the number of cases (default 10,000).
- `TLOG_LEAN_SEED` fixes the seed. The seed in use is printed.

The oracle's protocol is documented at the top of `TlogOracle/Main.lean`.

### Replaying a failing case

On a mismatch, the test prints the shrunk case as one JSON line in the
oracle's request format, with the oracle's and the Rust's answers. To replay
it:

```sh
cd proofs/tlog
echo '<line>' | lake exe tlog-oracle --hash sha256   # or sha384
```

To replay the whole run, set `TLOG_LEAN_SEED` to the printed seed.

### Known divergence D1: Rust is stricter at n = 0

Take an empty subtree `[0, 0)` of a tree with `n = 0`, an empty proof and
subtree hash `HASH()`.

- The model follows -09 §4.4.3 step 2 literally and accepts any root hash.
- `verify_subtree_consistency_proof` and `verify_consistency_proof` also
  require `root_hash == HASH()`.

The test expects exactly this pattern and counts it. Any other mismatch fails
the test. `upstream/main` behaves the same way. The Rust is left as it is.
