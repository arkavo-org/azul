import Tlog.Proofs.Truncate

/-!
# §4.4.3 is `consEval`

For a nonempty valid subtree, `verifyConsistency` accepts exactly when the
proof has the length of `SUBTREE_PROOF` and `consEval` reconstructs the
node hash and the root hash.
-/

namespace Tlog

variable {α : Type}

/-- The `(fn, sn, tn)` evolution of step 8 does not depend on the hashes, so
two proofs that both drive `tn` to zero have the same length. -/
theorem consLoop_len_unique (H : HashInput α → α) :
    ∀ (p q : List α) (f s t : Nat) (fr sr fr' sr' : α) (a a' : α × α),
      consLoop H p f s t fr sr = some (0, a) → consLoop H q f s t fr' sr' = some (0, a') →
      p.length = q.length := by
  intro p
  induction p with
  | nil =>
    intro q f s t fr sr fr' sr' a a' hp hq
    simp only [consLoop, Option.some.injEq, Prod.mk.injEq] at hp
    cases q with
    | nil => rfl
    | cons d ds => simp [consLoop, hp.1] at hq
  | cons c cs ih =>
    intro q f s t fr sr fr' sr' a a' hp hq
    cases q with
    | nil =>
      simp only [consLoop, Option.some.injEq, Prod.mk.injEq] at hq
      simp [consLoop, hq.1] at hp
    | cons d ds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      simp only [consLoop] at hp hq
      split at hp
      · cases hp
      split at hp
      · rename_i h1 h2
        simp only [h1, h2, ↓reduceIte] at hq
        exact ih ds _ _ _ _ _ _ _ a a' hp hq
      · rename_i h1 h2
        simp only [h1, h2, ↓reduceIte] at hq
        exact ih ds _ _ _ _ _ _ _ a a' hp hq

theorem initLoop_len_unique (H : HashInput α → α) (p q : List α) (f s t : Nat) (h h' : α)
    (a a' : α × α) (hp : initLoop H p f s t h = some (0, a))
    (hq : initLoop H q f s t h' = some (0, a')) : p.length = q.length := by
  by_cases hfs : f = s
  · subst hfs
    rw [initLoop_eq] at hp hq
    exact consLoop_len_unique H p q _ _ _ _ _ _ _ a a' hp hq
  · cases p with
    | nil => simp [initLoop, hfs] at hp
    | cons c cs =>
      cases q with
      | nil => simp [initLoop, hfs] at hq
      | cons d ds =>
        rw [initLoop_ne H c cs _ _ _ _ hfs] at hp
        rw [initLoop_ne H d ds _ _ _ _ hfs] at hq
        simp only [List.length_cons, Nat.add_right_cancel_iff]
        exact consLoop_len_unique H cs ds _ _ _ _ _ _ _ a a' hp hq

theorem verifyConsistency_eq_initLoop [DecidableEq α] (H : HashInput α → α) (e : α)
    (p : List α) (n : Nat) (root : α) (lo hi : Nat) (h : α) (hv : Valid lo hi) (hn : hi ≤ n)
    (hne : lo ≠ hi) :
    verifyConsistency H e p n root lo hi h =
      match initLoop H p (truncate lo hi n).1 (truncate lo hi n).2.1 (truncate lo hi n).2.2 h with
      | none => false
      | some r => decide (r.1 = 0 ∧ r.2.1 = h ∧ r.2.2 = root) := by
  unfold verifyConsistency initLoop truncate
  simp only [hv, hn, and_self, not_true_eq_false, ↓reduceIte, hne]
  generalize (if hi - 1 = n - 1 then shiftUntilEq lo (hi - 1) (n - 1)
    else shiftWhileLsbNe lo (hi - 1) (n - 1)) = T
  obtain ⟨f, s, t⟩ := T
  by_cases hfs : f = s
  · simp only [hfs, ↓reduceIte]
    generalize consLoop H p s s t h h = R
    rcases R with _ | ⟨_, _, _⟩ <;> rfl
  · cases p
    · simp only [hfs, ↓reduceIte]
    · simp only [hfs, ↓reduceIte]
      generalize consLoop H _ _ _ _ _ _ = R
      rcases R with _ | ⟨_, _, _⟩ <;> rfl

/-- The run lemma at the root, for a nonempty valid subtree. -/
theorem initLoop_root (H : HashInput α → α) (p : List α) (n lo hi : Nat) (h : α)
    (hv : Valid lo hi) (hn : hi ≤ n) (hlt : lo < hi) (hlen : p.length = consLen lo hi n true) :
    initLoop H p (truncate lo hi n).1 (truncate lo hi n).2.1 (truncate lo hi n).2.2 h =
      (consEval H lo hi n true p h).map fun r => (0, r.1, r.2) := by
  obtain ⟨t, htr, hT, hT'⟩ := truncate_spec lo hi n hlt hn hv.2
  rw [htr]
  have hn1 : n - 1 + 1 = n := by omega
  have hrun := run H lo hi (n - 1) t hlt (by omega) hv.2 (by rw [hn1]; exact hT)
    (by rw [hn1]; exact hT') n 0 lo true p [] h (by omega) (Nat.dvd_zero _) (by omega)
    (Or.inr (by omega)) (by omega) (fun _ => ⟨Nat.zero_le _, by omega⟩) (fun h' => by cases h')
    (by rw [Nat.sub_zero]; exact hlen)
  rw [List.append_nil, Nat.sub_zero] at hrun
  rw [hrun]
  have h0 : (n - 1) / 2 ^ clog2 n = 0 := Nat.div_eq_of_lt (by have := le_two_pow_clog2 n; omega)
  cases consEval H lo hi n true p h with
  | none => rfl
  | some r => simp [consLoop, h0]

theorem genDom_of_valid {lo hi n : Nat} (hv : Valid lo hi) (hn : hi ≤ n) (hlt : lo < hi) :
    GenDom lo hi n true :=
  ⟨hlt, hn, fun h => absurd h (by decide), hv.2⟩

/-- Soundness direction: an accepted proof of a nonempty subtree has the
right length, and `consEval` reconstructs `node_hash` and `root_hash`. -/
theorem verifyConsistency_accepts [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α) (hlt : lo < hi)
    (hacc : verifyConsistency H e p n root lo hi h = true) :
    Valid lo hi ∧ hi ≤ n ∧ p.length = consLen lo hi n true ∧
      consEval H lo hi n true p h = some (h, root) := by
  have hpre : Valid lo hi ∧ hi ≤ n := by
    apply Classical.byContradiction; intro hc
    simp [verifyConsistency, hc] at hacc
  obtain ⟨hv, hn⟩ := hpre
  rw [verifyConsistency_eq_initLoop H e p n root lo hi h hv hn (by omega)] at hacc
  split at hacc
  · cases hacc
  rename_i r hr
  simp only [decide_eq_true_eq] at hacc
  obtain ⟨hr0, hr1, hr2⟩ := hacc
  -- The length is forced: compare with a proof of the right length.
  have hlen : p.length = consLen lo hi n true := by
    obtain ⟨r', hr'⟩ := consEval_isSome H n lo hi true (List.replicate (consLen lo hi n true) h) h
      (genDom_of_valid hv hn hlt) (by simp)
    have hq := initLoop_root H (List.replicate (consLen lo hi n true) h) n lo hi h hv hn hlt
      (by simp)
    rw [hr'] at hq
    have hp : initLoop H p (truncate lo hi n).1 (truncate lo hi n).2.1 (truncate lo hi n).2.2 h =
        some (0, r.2) := by rw [hr, ← hr0]
    have := initLoop_len_unique H p _ _ _ _ h h r.2 r' hp (by rw [hq]; rfl)
    simpa using this
  refine ⟨hv, hn, hlen, ?_⟩
  rw [initLoop_root H p n lo hi h hv hn hlt hlen] at hr
  obtain ⟨r', hc, hr'⟩ := Option.map_eq_some_iff.1 hr
  rw [hc]
  subst hr'
  rw [← hr1, ← hr2]

/-- Completeness direction. -/
theorem verifyConsistency_of_consEval [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α) (hv : Valid lo hi) (hn : hi ≤ n) (hlt : lo < hi)
    (hlen : p.length = consLen lo hi n true) (hev : consEval H lo hi n true p h = some (h, root)) :
    verifyConsistency H e p n root lo hi h = true := by
  rw [verifyConsistency_eq_initLoop H e p n root lo hi h hv hn (by omega),
    initLoop_root H p n lo hi h hv hn hlt hlen, hev]
  simp

end Tlog
