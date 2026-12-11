import Tlog.Inclusion
import Tlog.Consistency

/-!
# Classic (RFC 9162) wrappers

`lib.rs` implements the RFC 9162 verifiers as thin layers over the PLANTS
procedures. PLANTS-09 says how the two relate:

* §4.3.2: "This is the same as the procedure in Section 2.1.3.2 of
  [RFC9162], where leaf_index is index - start, tree_size is end - start".
* §4.4.1: "When start is zero, this computes a Merkle consistency proof:
  SUBTREE_PROOF(0, end, D_n) = PROOF(end, D_n)". "When end = start + 1,
  this computes a Merkle inclusion proof: SUBTREE_PROOF(start, start + 1,
  D_n) = PATH(start, D_n)".

The wrappers below are defined that way: §4.3.3 on `[0, tree_size)` and
§4.4.3 on `[0, m)`. RFC 9162 §2.1.4.2 defines consistency verification only
for `0 < first < second`. The `m = 0` and `m = n` cases come from §4.4.3,
the `m = 0` case through its step 2 (empty proof, `m_hash = HASH()`).

The literal RFC 9162 procedures are transliterated as well
(`rfcVerifyInclusion`, `rfcProof`, `rfcVerifyConsistency`). Theorem 7 proves
that they agree with the wrappers on the RFC's domain.
-/

namespace Tlog

variable {α : Type}

/-- Model of `verify_inclusion_proof(proof, tree_size, root_hash, leaf_index,
leaf_hash)`: PLANTS-09 §4.3.3 on the subtree `[0, tree_size)`. -/
def verifyInclusionProof [DecidableEq α] (H : HashInput α → α) (proof : List α)
    (treeSize : Nat) (rootHash : α) (leafIndex : Nat) (leafHash : α) : Bool :=
  verifyInclusion H proof 0 treeSize leafIndex leafHash rootHash

/-- Model of `verify_consistency_proof(proof, n, root_hash, m, m_hash)`:
PLANTS-09 §4.4.3 on the subtree `[0, m)`. -/
def verifyConsistencyProof [DecidableEq α] (H : HashInput α → α) (e : α) (proof : List α)
    (n : Nat) (rootHash : α) (m : Nat) (mHash : α) : Bool :=
  verifyConsistency H e proof n rootHash 0 m mHash

/-! ## RFC 9162, literally -/

/-- RFC 9162 §2.1.3.2 step 4, over the remaining inclusion path. Returns the
final `(sn, r)`, or `none` for "fail the proof verification". -/
def rfcInclLoop (H : HashInput α → α) : List α → Nat → Nat → α → Option (Nat × α)
  | [], _, sn, r => some (sn, r)
  -- 4. For each value p in the inclusion_path array:
  | p :: ps, fn, sn, r =>
    -- a. If sn is 0, then stop the iteration and fail the proof verification.
    if sn = 0 then none
    -- b. If LSB(fn) is set, or if fn is equal to sn, then:
    else if lsb fn ∨ fn = sn then
      -- i. Set r to HASH(0x01 || p || r).
      let r := H (.node p r)
      -- ii. If LSB(fn) is not set, then right-shift both fn and sn equally
      --     until either LSB(fn) is set or fn is 0.
      let (fn, sn) := shiftUntilLsb fn sn
      -- c. Finally, right-shift both fn and sn one time.
      rfcInclLoop H ps (fn / 2) (sn / 2) r
    -- Otherwise:
    else
      -- i. Set r to HASH(0x01 || r || p).
      -- c. Finally, right-shift both fn and sn one time.
      rfcInclLoop H ps (fn / 2) (sn / 2) (H (.node r p))

/-- RFC 9162 §2.1.3.2 "Verifying an Inclusion Proof". -/
def rfcVerifyInclusion [DecidableEq α] (H : HashInput α → α) (leafIndex treeSize : Nat)
    (hash : α) (inclusionPath : List α) (rootHash : α) : Bool :=
  -- 1. If leaf_index is greater than or equal to tree_size, then fail.
  if leafIndex ≥ treeSize then false
  else
    -- 2. Set fn to leaf_index and sn to tree_size - 1.
    -- 3. Set r to hash.
    match rfcInclLoop H inclusionPath leafIndex (treeSize - 1) hash with
    | none => false
    -- 5. Compare sn to 0. Compare r against the root_hash. If sn is equal to
    --    0 and r and the root_hash are equal, then the log has proven the
    --    inclusion of hash. Otherwise, fail the proof verification.
    | some (sn, r) => decide (sn = 0 ∧ r = rootHash)

/-- RFC 9162 §2.1.4.1 `SUBPROOF(m, D_n, b)`:

* `SUBPROOF(m, D_m, true) = {}`, `SUBPROOF(m, D_m, false) = {MTH(D_m)}`
* for `m < n`, with `k` the largest power of two smaller than `n`:
  * m ≤ k: `SUBPROOF(m, D[0:k], b) : MTH(D[k:n])`
  * m > k: `SUBPROOF(m - k, D[k:n], false) : MTH(D[0:k])`

The `n ≤ 1` fallback is outside the RFC's domain (`0 < m < n`). -/
def rfcSubproof (H : HashInput α → α) (e : α) (m : Nat) (D : List ByteArray) (b : Bool) :
    List α :=
  if m = D.length then
    if b then [] else [mth H e D]
  else if _h : D.length ≤ 1 then
    []
  else
    let k := largestPow2Lt D.length
    if m ≤ k then rfcSubproof H e m (D.take k) b ++ [mth H e (D.drop k)]
    else rfcSubproof H e (m - k) (D.drop k) false ++ [mth H e (D.take k)]
termination_by D.length
decreasing_by
  all_goals
    have := largestPow2Lt_lt (n := D.length) (by omega)
    have := largestPow2Lt_pos D.length
    simp only [List.length_take, List.length_drop]
    omega

/-- RFC 9162 §2.1.4.1 `PROOF(m, D_n) = SUBPROOF(m, D_n, true)`. -/
def rfcProof (H : HashInput α → α) (e : α) (m : Nat) (D : List ByteArray) : List α :=
  rfcSubproof H e m D true

/-- RFC 9162 §2.1.4.2 step 4: "right-shift both fn and sn equally until
LSB(fn) is not set". Terminates because `LSB(fn)` set implies `fn > 0`. -/
def shiftWhileLsb (fn sn : Nat) : Nat × Nat :=
  if lsb fn then shiftWhileLsb (fn / 2) (sn / 2) else (fn, sn)
termination_by fn
decreasing_by
  simp only [lsb, beq_iff_eq] at *
  omega

/-- RFC 9162 §2.1.4.2 step 6, over the rest of the consistency path. Returns
the final `(sn, fr, sr)`, or `none` for "fail the proof verification". -/
def rfcConsLoop (H : HashInput α → α) : List α → Nat → Nat → α → α → Option (Nat × α × α)
  | [], _, sn, fr, sr => some (sn, fr, sr)
  -- 6. For each subsequent value c in the consistency_path array:
  | c :: cs, fn, sn, fr, sr =>
    -- a. If sn is 0, then stop the iteration and fail the proof verification.
    if sn = 0 then none
    -- b. If LSB(fn) is set, or if fn is equal to sn, then:
    else if lsb fn ∨ fn = sn then
      -- i. Set fr to HASH(0x01 || c || fr).
      -- ii. Set sr to HASH(0x01 || c || sr).
      let fr := H (.node c fr)
      let sr := H (.node c sr)
      -- iii. If LSB(fn) is not set, then right-shift both fn and sn equally
      --      until either LSB(fn) is set or fn is 0.
      let (fn, sn) := shiftUntilLsb fn sn
      -- c. Finally, right-shift both fn and sn one time.
      rfcConsLoop H cs (fn / 2) (sn / 2) fr sr
    -- Otherwise:
    else
      -- i. Set sr to HASH(0x01 || sr || c).
      -- c. Finally, right-shift both fn and sn one time.
      rfcConsLoop H cs (fn / 2) (sn / 2) fr (H (.node sr c))

/-- RFC 9162 §2.1.4.2 "Verifying Consistency between Two Tree Heads".
The RFC states the precondition `0 < first < second` but does not check
it; this transliteration does not check it either. -/
def rfcVerifyConsistency [DecidableEq α] (H : HashInput α → α) (first second : Nat)
    (firstHash secondHash : α) (consistencyPath : List α) : Bool :=
  -- 1. If consistency_path is an empty array, stop and fail the proof verification.
  if consistencyPath = [] then false
  else
    -- 2. If first is an exact power of 2, then prepend first_hash to the
    --    consistency_path array.
    let path := if IsPow2 first then firstHash :: consistencyPath else consistencyPath
    -- 3. Set fn to first - 1 and sn to second - 1.
    -- 4. If LSB(fn) is set, then right-shift both fn and sn equally until
    --    LSB(fn) is not set.
    let (fn, sn) := shiftWhileLsb (first - 1) (second - 1)
    match path with
    | [] => false
    -- 5. Set both fr and sr to the first value in the consistency_path array.
    | c0 :: cs =>
      match rfcConsLoop H cs fn sn c0 c0 with
      | none => false
      -- 7. Verify that the fr calculated is equal to the first_hash supplied,
      --    that the sr calculated is equal to the second_hash supplied, and
      --    that sn is 0.
      | some (sn, fr, sr) => decide (fr = firstHash ∧ sr = secondHash ∧ sn = 0)

end Tlog
