import Tlog.Consistency
import Tlog.Lemmas.BitCeil

/-!
# Top-down evaluation of a consistency proof

`consEval` evaluates a proof by the recursion of `SUBTREE_SUBPROOF`
(PLANTS-09 §4.4.1), consuming proof elements from the end of the array. It
returns `(fr, sr)`: the reconstructed hash of the subtree and of the tree.
It is a proof device only: the theorems are about `verifyConsistency`, and
`Tlog.Proofs.Run` shows that the bottom-up loop of §4.4.3 computes the same
thing. Inclusion proofs are the special case `[i, i + 1)`.
-/

namespace Tlog

variable {α : Type}

/-- Top-down evaluation, following `subtreeSubproof`. `h` is `node_hash`. -/
def consEval (H : HashInput α → α) (lo hi M : Nat) (b : Bool) (p : List α) (h : α) :
    Option (α × α) :=
  if lo = 0 ∧ hi = M then
    if b then (if p = [] then some (h, h) else none)
    else match p with
      | [c] => some (c, c)
      | _ => none
  else if _h : M ≤ 1 then none
  else
    let k := largestPow2Lt M
    match p.getLast? with
    | none => none
    | some x =>
      if hi ≤ k then
        (consEval H lo hi k b p.dropLast h).map fun r => (r.1, H (.node r.2 x))
      else if k ≤ lo then
        (consEval H (lo - k) (hi - k) (M - k) b p.dropLast h).map fun r => (r.1, H (.node x r.2))
      else
        (consEval H 0 (hi - k) (M - k) false p.dropLast h).map
          fun r => (H (.node x r.1), H (.node x r.2))
termination_by M
decreasing_by
  all_goals
    have := largestPow2Lt_lt (n := M) (by omega)
    have := largestPow2Lt_pos M
    omega

/-- The number of proof elements `consEval` consumes. -/
def consLen (lo hi M : Nat) (b : Bool) : Nat :=
  if lo = 0 ∧ hi = M then (if b then 0 else 1)
  else if _h : M ≤ 1 then 0
  else
    let k := largestPow2Lt M
    if hi ≤ k then consLen lo hi k b + 1
    else if k ≤ lo then consLen (lo - k) (hi - k) (M - k) b + 1
    else consLen 0 (hi - k) (M - k) false + 1
termination_by M
decreasing_by
  all_goals
    have := largestPow2Lt_lt (n := M) (by omega)
    have := largestPow2Lt_pos M
    omega

/-- The domain on which `SUBTREE_SUBPROOF(lo, hi, D_M, b)` is called: a
nonempty valid subtree, which starts at zero when `b` is false. -/
def GenDom (lo hi M : Nat) (b : Bool) : Prop :=
  lo < hi ∧ hi ≤ M ∧ (b = false → lo = 0) ∧ bitCeil (hi - lo) ∣ lo

/-- Steps 6 and 7 of §4.4.3 followed by the step 8 loop. -/
def initLoop (H : HashInput α → α) (proof : List α) (fn sn tn : Nat) (h : α) :
    Option (Nat × α × α) :=
  let init : Option (α × α × List α) :=
    if fn = sn then some (h, h, proof)
    else match proof with
      | [] => none
      | c :: cs => some (c, c, cs)
  match init with
  | none => none
  | some (fr, sr, rest) => consLoop H rest fn sn tn fr sr

/-- Steps 3 to 5 of §4.4.3. -/
def truncate (lo hi n : Nat) : Nat × Nat × Nat :=
  if hi - 1 = n - 1 then shiftUntilEq lo (hi - 1) (n - 1)
  else shiftWhileLsbNe lo (hi - 1) (n - 1)

/-- A finder for theorem 10: walks the `sr` chain of `consEval` against
`MTH` and returns the first pair of distinct hash inputs with equal hashes. -/
def consFind [DecidableEq α] (H : HashInput α → α) (e : α) (lo hi : Nat) (D : List ByteArray)
    (b : Bool) (p : List α) (h : α) : Option (HashInput α × HashInput α) :=
  if lo = 0 ∧ hi = D.length then none
  else if _h : D.length ≤ 1 then none
  else
    let k := largestPow2Lt D.length
    match p.getLast? with
    | none => none
    | some x =>
      let check (a b : HashInput α) (rest : Option (HashInput α × HashInput α)) :=
        if a ≠ b ∧ H a = H b then some (a, b) else rest
      let expected : HashInput α := .node (mth H e (D.take k)) (mth H e (D.drop k))
      if hi ≤ k then
        match consEval H lo hi k b p.dropLast h with
        | none => none
        | some r => check (.node r.2 x) expected
            (consFind H e lo hi (D.take k) b p.dropLast h)
      else if k ≤ lo then
        match consEval H (lo - k) (hi - k) (D.length - k) b p.dropLast h with
        | none => none
        | some r => check (.node x r.2) expected
            (consFind H e (lo - k) (hi - k) (D.drop k) b p.dropLast h)
      else
        match consEval H 0 (hi - k) (D.length - k) false p.dropLast h with
        | none => none
        | some r => check (.node x r.2) expected
            (consFind H e 0 (hi - k) (D.drop k) false p.dropLast h)
termination_by D.length
decreasing_by
  all_goals
    have := largestPow2Lt_lt (n := D.length) (by omega)
    have := largestPow2Lt_pos D.length
    simp only [List.length_take, List.length_drop]
    omega

end Tlog
