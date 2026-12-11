import Tlog.MTH
import Tlog.Subtree

/-!
# Subtree inclusion proofs (PLANTS-09 §4.3)

* `path`: generating, RFC 9162 §2.1.3.1 `PATH(m, D_n)`. PLANTS-09 §4.3
  defines a subtree inclusion proof for `index` in `[start, end)` as
  `PATH(index - start, D[start:end])`.
* `evaluateInclusion`: evaluating, PLANTS-09 §4.3.2.
* `verifyInclusion`: verifying, PLANTS-09 §4.3.3.

Loops are written as structural recursion over the proof array, with the
loop variables passed as arguments. Comments give the spec step numbers.
-/

namespace Tlog

variable {α : Type}

/-- RFC 9162 §2.1.3.1 `PATH(m, D_n)`, for `0 ≤ m < n`:

* `PATH(0, {d[0]}) = {}`
* for `n > 1`, with `k` the largest power of two smaller than `n`,
  `PATH(m, D_n) = PATH(m, D[0:k]) : MTH(D[k:n])` for `m < k`, and
  `PATH(m, D_n) = PATH(m - k, D[k:n]) : MTH(D[0:k])` for `m ≥ k`.

Lists of length 0 (outside the domain) and 1 map to `{}`. -/
def path (H : HashInput α → α) (e : α) (m : Nat) (D : List ByteArray) : List α :=
  if _h : D.length ≤ 1 then []
  else
    let k := largestPow2Lt D.length
    if m < k then path H e m (D.take k) ++ [mth H e (D.drop k)]
    else path H e (m - k) (D.drop k) ++ [mth H e (D.take k)]
termination_by D.length
decreasing_by
  all_goals
    have := largestPow2Lt_lt (n := D.length) (by omega)
    have := largestPow2Lt_pos D.length
    simp only [List.length_take, List.length_drop]
    omega

/-- "Until LSB(fn) is set, right-shift fn and sn equally."

As written, the loop does not terminate when `fn = 0`. Both procedures
reach it only with `fn = sn ≠ 0` (they fail first when `sn = 0`), so the
`fn = 0` stop is unreachable. Lean needs it for totality. RFC 9162
§2.1.3.2 step 4.b.ii states the same guard explicitly ("or fn is 0"). -/
def shiftUntilLsb (fn sn : Nat) : Nat × Nat :=
  if fn = 0 ∨ lsb fn then (fn, sn) else shiftUntilLsb (fn / 2) (sn / 2)
termination_by fn
decreasing_by omega

/-- PLANTS-09 §4.3.2 steps 4 to 6, over the remaining proof array. -/
def evalLoop (H : HashInput α → α) : List α → Nat → Nat → α → Option α
  -- 5. If sn is not zero, fail proof evaluation.
  -- 6. Return r as the expected subtree hash.
  | [], _, sn, r => if sn = 0 then some r else none
  -- 4. For each value p in the inclusion_proof array:
  | p :: ps, fn, sn, r =>
    -- 4.1. If sn is 0, then stop the iteration and fail proof evaluation.
    if sn = 0 then none
    -- 4.2. If LSB(fn) is set, or if fn is equal to sn, then:
    else if lsb fn ∨ fn = sn then
      -- 4.2.1. Set r to HASH(0x01 || p || r).
      let r := H (.node p r)
      -- 4.2.2. Until LSB(fn) is set, right-shift fn and sn equally.
      let (fn, sn) := shiftUntilLsb fn sn
      -- 4.3. Finally, right-shift both fn and sn one time.
      evalLoop H ps (fn / 2) (sn / 2) r
    -- Otherwise:
    else
      -- 4.2.1'. Set r to HASH(0x01 || r || p).
      let r := H (.node r p)
      -- 4.3. Finally, right-shift both fn and sn one time.
      evalLoop H ps (fn / 2) (sn / 2) r

/-- PLANTS-09 §4.3.2 "Evaluating a Subtree Inclusion Proof", for entry
`index` with hash `entryHash` of the subtree `[lo, hi)`. `none` is "fail
proof evaluation". -/
def evaluateInclusion (H : HashInput α → α) (proof : List α) (lo hi index : Nat)
    (entryHash : α) : Option α :=
  -- 1. Check that [start, end) is a valid subtree (Section 4.1), and that
  --    start <= index < end. If either does not hold, fail proof evaluation.
  if Valid lo hi ∧ lo ≤ index ∧ index < hi then
    -- 2. Set fn to index - start and sn to end - start - 1.
    -- 3. Set r to entry_hash.
    evalLoop H proof (index - lo) (hi - lo - 1) entryHash
  else
    none

/-- PLANTS-09 §4.3.3 "Verifying a Subtree Inclusion Proof", against the
subtree hash `subtreeHash`. -/
def verifyInclusion [DecidableEq α] (H : HashInput α → α) (proof : List α)
    (lo hi index : Nat) (entryHash subtreeHash : α) : Bool :=
  -- 1. Let expected_subtree_hash be the result of evaluating the inclusion
  --    proof as described Section 4.3.2. If evaluation fails, fail the proof
  --    verification.
  match evaluateInclusion H proof lo hi index entryHash with
  | none => false
  -- 2. If subtree_hash is equal to expected_subtree_hash, the entry is
  --    contained in the subtree. Otherwise, fail the proof verification.
  | some expected => decide (subtreeHash = expected)

end Tlog
