import TlogOracle.Protocol
import TlogOracle.SelfTest

/-!
# `tlog-oracle`: the executable model, for differential testing

```
lake exe tlog-oracle --hash sha256|sha384     # JSON lines on stdin, JSON lines on stdout
lake exe tlog-oracle --self-test [--vectors DIR]
```

The oracle runs the Lean model's own definitions (`Tlog.subtreeNew`,
`Tlog.splitInterval`, `Tlog.mth`, `Tlog.evaluateInclusion`,
`Tlog.verifyInclusion`, `Tlog.verifyConsistency`, `Tlog.verifyInclusionProof`,
`Tlog.verifyConsistencyProof`) with `α := ByteArray` and

* `H (.leaf d)   = SHA(0x00 ‖ d)`
* `H (.node l r) = SHA(0x01 ‖ l ‖ r)`
* `e             = SHA("")`

where `SHA` is SHA-256 or SHA-384 (FIPS 180-4, `TlogOracle.Sha2`). This matches
`record_hash`, `node_hash` and `EMPTY_HASH` in `crates/tlog_core`.
`crates/tlog_core/tests/lean_oracle.rs` streams cases through one oracle process
and compares against the Rust.

## Build

`lake build tlog-oracle`. The modules it imports belong to the `TlogOracle`
library in `lakefile.lean`, because Lake builds only an executable's root
module.

## Wire protocol

One JSON object per line in, exactly one JSON object per line out, flushed after
each line. The process exits at end of input.

Encoding:

* `u64` values are decimal strings (`"18446744073709551615"`), so `u64::MAX`
  round-trips exactly. Values of 2^64 or more are rejected.
* Hashes and leaf data are lowercase hex strings (any even length; the oracle
  does not check hash length).
* A request has `"op"` and may have `"id"`, any JSON value, echoed back as `"id"`.

Responses:

* Malformed request (bad JSON, unknown op, missing or ill-typed field):
  `{"id"?: ..., "error": "<message>"}`.
* Otherwise `{"id"?: ..., "op": "<op>", ...}` with the fields below.

Operations (request fields, then response fields):

* `subtree_new {lo, hi}` runs `subtreeNew`.
  Accept: `{"accept": true, "lo", "hi"}`.
* `split_interval {lo, hi}` runs `splitInterval`.
  Accept: `{"accept": true, "left": {"lo","hi"}, "right": {"lo","hi"}}`.
* `mth {leaves: [hex...]}` runs `mth`. Response: `{"hash": hex}` (no `accept`).
* `evaluate_subtree_inclusion_proof {proof: [hex...], lo, hi, index, entry_hash}`
  runs `evaluateInclusion`. Accept: `{"accept": true, "hash": hex}`.
* `verify_subtree_inclusion_proof {proof, lo, hi, index, entry_hash, subtree_hash}`
  runs `verifyInclusion`. Accept: `{"accept": true}`.
* `verify_subtree_consistency_proof {proof, n, root_hash, lo, hi, subtree_hash}`
  runs `verifyConsistency`. Accept: `{"accept": true}`.
* `verify_inclusion_proof {proof, tree_size, root_hash, leaf_index, leaf_hash}`
  runs `verifyInclusionProof`. Accept: `{"accept": true}`.
* `verify_consistency_proof {proof, n, root_hash, m, m_hash}`
  runs `verifyConsistencyProof`. Accept: `{"accept": true}`.

Every rejection is `{"accept": false, "kind": K, "why": W}`.

## Error kinds

The model returns only `none` or `false`. The oracle adds a coarse reason,
computed from the model's own step-1 predicates, with no instrumentation:

* `kind = "precondition"`: a step-1 check failed, so no proof was ever examined.
  `why` is one of
  * `invalid_subtree`: `¬ Valid lo hi` (`subtree_new`, and step 1 of the
    inclusion and consistency operations; for `verify_inclusion_proof` and
    `verify_consistency_proof` the subtree is `[0, tree_size)` or `[0, m)`,
    which is always valid),
  * `lo_gt_hi`: `split_interval` with `lo > hi`,
  * `index_out_of_range`: `¬ (lo ≤ index < hi)` (inclusion operations),
  * `end_gt_n`: `¬ (hi ≤ n)` (consistency operations; `hi = m` for the classic one).
  The checks are tried in the order listed, as in the spec.
* `kind = "proof"` (`why = "proof"`): step 1 passed; the procedure then failed
  (a loop step failed, a length or `sn`/`tn` check failed, or a hash differed).

Mapping to `tlog_core::TlogError`, as interpreted from `lib.rs`. The differential
test compares error variants only, never message text:

* `invalid_subtree`, `lo_gt_hi` correspond to `ConditionNotMet`: `Subtree::new`
  and `Subtree::split_interval` return it. Rust's verifiers take an already-built
  `&Subtree`, so the Rust side of the test reaches this case through
  `Subtree::new`. Clean.
* `index_out_of_range`, `end_gt_n` and `proof` all correspond to `InvalidProof`
  (the evaluator and the verifiers return it for an index outside the subtree,
  for `end > n`, and for every failure of the procedure itself). Not clean:
  Rust has one variant where the model has a precondition failure and a proof
  failure, so the test cannot check the oracle's `precondition` / `proof`
  split on the Rust side, only that Rust also rejects with `InvalidProof`.
* `verify_consistency_proof` with `m = 0` is a special case in Rust (it never
  builds a `Subtree`). Its rejections are `InvalidProof`, which the model calls
  `proof` (`m = 0 <= n` passes step 1). Clean.
* Known divergence D1: with an empty subtree, `n = 0`, an empty proof and
  subtree hash `HASH()`, the model accepts any root; Rust additionally requires
  `root_hash = HASH()`.

## Self-test

`--self-test` checks SHA-256 and SHA-384 against the FIPS 180-4 example
messages, then the model through `handle` (the same code path as the JSON
protocol) against the large subtree vectors, PLANTS-09 Appendix C.1 with real
SHA-256, and PLANTS-09 Appendix C.2. It exits nonzero on any failure.
-/

open TlogOracle

/-- Read requests until end of input. -/
partial def serve (m : Model) (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (handleLine m line.trimAsciiEnd.toString)
  stdout.flush
  serve m stdin stdout

def usage : IO UInt32 := do
  IO.eprintln "usage: tlog-oracle --hash sha256|sha384\n       tlog-oracle --self-test [--vectors DIR]"
  return 2

/-- Relative to `proofs/tlog`, where `lake exe` is run. -/
def defaultVectors : String := "../../crates/tlog_core/tests/vectors"

def selfTest (dir : String) : IO UInt32 := do
  let failures ← runSelfTest dir
  return if failures == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--hash", name] =>
    match HashAlg.parse? name with
    | some a =>
      serve (Model.ofAlg a) (← IO.getStdin) (← IO.getStdout)
      return 0
    | none => usage
  | ["--self-test"] => selfTest defaultVectors
  | ["--self-test", "--vectors", dir] => selfTest dir
  | _ => usage
