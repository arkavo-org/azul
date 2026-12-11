import Tlog.MTH
import Tlog.Subtree

/-!
# Subtree consistency proofs (PLANTS-09 §4.4)

* `subtreeProof`: generating, PLANTS-09 §4.4.1 `SUBTREE_PROOF`.
* `verifyConsistency`: verifying, PLANTS-09 §4.4.3.
-/

namespace Tlog

variable {α : Type}

/-- PLANTS-09 §4.4.1 `SUBTREE_SUBPROOF(start, end, D_n, b)`:

* `SUBTREE_SUBPROOF(0, n, D_n, true) = {}`
* `SUBTREE_SUBPROOF(0, n, D_n, false) = {MTH(D_n)}`
* "Otherwise, n > 1." With `k` the largest power of two smaller than `n`:
  * end ≤ k: `SUBTREE_SUBPROOF(start, end, D[0:k], b) : MTH(D[k:n])`
  * k ≤ start: `SUBTREE_SUBPROOF(start - k, end - k, D[k:n], b) : MTH(D[0:k])`
  * otherwise (start < k < end, which implies start = 0):
    `SUBTREE_SUBPROOF(0, end - k, D[k:n], false) : MTH(D[0:k])`

The `n ≤ 1` fallback is outside the spec's domain (a valid nonempty subtree
with `end ≤ n`), and is unreachable from `subtreeProof` on that domain. -/
def subtreeSubproof (H : HashInput α → α) (e : α) (lo hi : Nat) (D : List ByteArray)
    (b : Bool) : List α :=
  if lo = 0 ∧ hi = D.length then
    if b then [] else [mth H e D]
  else if _h : D.length ≤ 1 then
    []
  else
    let k := largestPow2Lt D.length
    if hi ≤ k then
      subtreeSubproof H e lo hi (D.take k) b ++ [mth H e (D.drop k)]
    else if k ≤ lo then
      subtreeSubproof H e (lo - k) (hi - k) (D.drop k) b ++ [mth H e (D.take k)]
    else
      subtreeSubproof H e 0 (hi - k) (D.drop k) false ++ [mth H e (D.take k)]
termination_by D.length
decreasing_by
  all_goals
    have := largestPow2Lt_lt (n := D.length) (by omega)
    have := largestPow2Lt_pos D.length
    simp only [List.length_take, List.length_drop]
    omega

/-- PLANTS-09 §4.4.1 `SUBTREE_PROOF(start, end, D_n)`:

* `SUBTREE_PROOF(start, start, D_n) = {}`
* otherwise `SUBTREE_PROOF(start, end, D_n) = SUBTREE_SUBPROOF(start, end, D_n, true)`. -/
def subtreeProof (H : HashInput α → α) (e : α) (lo hi : Nat) (D : List ByteArray) :
    List α :=
  if lo = hi then [] else subtreeSubproof H e lo hi D true

/-- Step 4.1: "Until fn is sn, right-shift fn, sn, and tn equally."
Terminates because the shift is strict while `fn ≠ sn`. -/
def shiftUntilEq (fn sn tn : Nat) : Nat × Nat × Nat :=
  if fn = sn then (fn, sn, tn) else shiftUntilEq (fn / 2) (sn / 2) (tn / 2)
termination_by fn + sn
decreasing_by omega

/-- Step 5.1: "Until fn is sn or LSB(sn) is not set, right-shift fn, sn, and
tn equally." Terminates because `LSB(sn)` set implies `sn > 0`. -/
def shiftWhileLsbNe (fn sn tn : Nat) : Nat × Nat × Nat :=
  if fn = sn ∨ !lsb sn then (fn, sn, tn) else shiftWhileLsbNe (fn / 2) (sn / 2) (tn / 2)
termination_by sn
decreasing_by
  simp only [lsb, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at *
  omega

/-- Step 8.2.3: "Until LSB(sn) is set, right-shift fn, sn, and tn equally."

As written, the loop does not terminate when `sn = 0`. The procedure reaches
it only with `sn = tn ≠ 0` (step 8.1 fails first when `tn = 0`), so the
`sn = 0` stop is unreachable. Lean needs it for totality. -/
def shiftUntilLsbSn (fn sn tn : Nat) : Nat × Nat × Nat :=
  if sn = 0 ∨ lsb sn then (fn, sn, tn) else shiftUntilLsbSn (fn / 2) (sn / 2) (tn / 2)
termination_by sn
decreasing_by omega

/-- PLANTS-09 §4.4.3 step 8, over the remaining proof array. Returns the
final `(tn, fr, sr)`, or `none` for "fail the proof verification". -/
def consLoop (H : HashInput α → α) : List α → Nat → Nat → Nat → α → α → Option (Nat × α × α)
  | [], _, _, tn, fr, sr => some (tn, fr, sr)
  -- 8. For each value c in the proof array:
  | c :: cs, fn, sn, tn, fr, sr =>
    -- 8.1. If tn is 0, then stop the iteration and fail the proof verification.
    if tn = 0 then none
    -- 8.2. If LSB(sn) is set, or if sn is equal to tn, then:
    else if lsb sn ∨ sn = tn then
      -- 8.2.1. If fn < sn, set fr to HASH(0x01 || c || fr).
      let fr := if fn < sn then H (.node c fr) else fr
      -- 8.2.2. Set sr to HASH(0x01 || c || sr).
      let sr := H (.node c sr)
      -- 8.2.3. Until LSB(sn) is set, right-shift fn, sn, and tn equally.
      let (fn, sn, tn) := shiftUntilLsbSn fn sn tn
      -- 8.4. Right-shift fn, sn, and tn once more.
      consLoop H cs (fn / 2) (sn / 2) (tn / 2) fr sr
    -- 8.3. Otherwise:
    else
      -- 8.3.1. Set sr to HASH(0x01 || sr || c).
      let sr := H (.node sr c)
      -- 8.4. Right-shift fn, sn, and tn once more.
      consLoop H cs (fn / 2) (sn / 2) (tn / 2) fr sr

/-- PLANTS-09 §4.4.3 "Verifying a Subtree Consistency Proof": a Merkle Tree
over `n` elements with hash `rootHash`, the subtree `[lo, hi)` with hash
`nodeHash`, and the consistency proof `proof`. `e` is `HASH()`, the hash of
the empty string. Argument order follows `verify_subtree_consistency_proof`. -/
def verifyConsistency [DecidableEq α] (H : HashInput α → α) (e : α) (proof : List α)
    (n : Nat) (rootHash : α) (lo hi : Nat) (nodeHash : α) : Bool :=
  -- 1. Check that [start, end) is a valid subtree (Section 4.1), and that
  --    end <= n. If either does not hold, fail proof verification.
  if ¬ (Valid lo hi ∧ hi ≤ n) then false
  -- 2. If start equals end, check the following conditions:
  --    * proof is an empty array.
  --    * node_hash is equal to HASH(), the hash of the empty string.
  --    If either condition does not hold, stop and fail the proof
  --    verification. If both hold, stop and accept the proof.
  else if lo = hi then decide (proof = [] ∧ nodeHash = e)
  else
    -- 3. Set fn to start, sn to end - 1, and tn to n - 1.
    let fn := lo
    let sn := hi - 1
    let tn := n - 1
    -- 4. If sn is tn, then: 4.1. Until fn is sn, right-shift fn, sn, and tn equally.
    -- 5. Otherwise: 5.1. Until fn is sn or LSB(sn) is not set, right-shift fn,
    --    sn, and tn equally.
    let (fn, sn, tn) := if sn = tn then shiftUntilEq fn sn tn else shiftWhileLsbNe fn sn tn
    -- 6. If fn is sn, set fr and sr to node_hash.
    -- 7. Otherwise:
    --    7.1. If proof is an empty array, stop and fail verification.
    --    7.2. Remove the first value of the proof array and set fr and sr to
    --         the removed value.
    let init : Option (α × α × List α) :=
      if fn = sn then some (nodeHash, nodeHash, proof)
      else match proof with
        | [] => none
        | c :: cs => some (c, c, cs)
    match init with
    | none => false
    | some (fr, sr, rest) =>
      -- 8. For each value c in the proof array: ...
      match consLoop H rest fn sn tn fr sr with
      | none => false
      -- 9. Compare tn to 0, fr to node_hash, and sr to root_hash. If any are
      --    not equal, fail the proof verification. If all are equal, accept.
      | some (tn, fr, sr) => decide (tn = 0 ∧ fr = nodeHash ∧ sr = rootHash)

end Tlog
