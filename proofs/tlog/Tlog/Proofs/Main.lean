import Tlog.Proofs.Incl

/-!
# Lemmas the headline theorems are assembled from

Each lemma here is one headline theorem minus the restatement: the files in
`Tlog.Proofs` do the work, `Tlog.Theorems` only cites these.
-/

namespace Tlog

variable {α : Type}

theorem valid_zero (n : Nat) : Valid 0 n := ⟨Nat.zero_le n, Nat.dvd_zero _⟩

theorem getElem_slice (D : List ByteArray) (lo hi i : Nat) (hn : hi ≤ D.length) (hlo : lo ≤ i)
    (hhi : i < hi) (h : i - lo < (slice D lo hi).length) :
    (slice D lo hi)[i - lo] = D[i]'(by omega) := by
  simp only [slice, List.getElem_take, List.getElem_drop]
  congr 1; omega

theorem evaluateInclusion_pre' (H : HashInput α → α) (p : List α) (lo hi i : Nat) (h r : α)
    (heval : evaluateInclusion H p lo hi i h = some r) : Valid lo hi ∧ lo ≤ i ∧ i < hi := by
  apply Classical.byContradiction
  intro hc
  simp [evaluateInclusion, hc] at heval

theorem verifyConsistency_pre' [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α)
    (hacc : verifyConsistency H e p n root lo hi h = true) : Valid lo hi ∧ hi ≤ n := by
  apply Classical.byContradiction
  intro hc
  simp [verifyConsistency, hc] at hacc

/-- Under the hypotheses of theorem 4, the evaluation is `consEval` on the
leaf, with `fr = h` and `sr = r`. -/
theorem inclusion_consEval (H : HashInput α → α) (p : List α) (lo hi i : Nat) (h r : α)
    (heval : evaluateInclusion H p lo hi i h = some r) :
    Valid lo hi ∧ lo ≤ i ∧ i < hi ∧
      consEval H (i - lo) (i - lo + 1) (hi - lo) true p h = some (h, r) ∧
      p.length = consLen (i - lo) (i - lo + 1) (hi - lo) true := by
  obtain ⟨hv, hlo, hhi⟩ := evaluateInclusion_pre' H p lo hi i h r heval
  rw [evaluateInclusion_eq H p lo hi i h hv hlo hhi] at heval
  split at heval
  · rename_i hlen
    obtain ⟨⟨fr, sr⟩, hc, hr⟩ := Option.map_eq_some_iff.1 heval
    simp only at hr
    subst hr
    have := consEval_leaf_fr H _ _ p h fr sr hc
    subst this
    exact ⟨hv, hlo, hhi, hc, hlen⟩
  · cases heval

theorem leaf_eq_mth_slice (H : HashInput α → α) (e : α) (D' : List ByteArray) (m : Nat)
    (hm : m < D'.length) : H (.leaf D'[m]) = mth H e (slice D' m (m + 1)) := by
  rw [slice_single D' m hm, mth_single]

/-- The collision finder of theorem 10a, as a `Prop`. -/
theorem inclusion_find [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (lo hi i : Nat) (h r : α) (D' : List ByteArray)
    (heval : evaluateInclusion H p lo hi i h = some r)
    (hr : r = mth H e D') (hlen : D'.length = hi - lo)
    (hbad : ¬ ∃ hlt : i - lo < D'.length, h = H (.leaf D'[i - lo])) :
    ∃ xy, consFind H e (i - lo) (i - lo + 1) D' true p h = some xy ∧
      xy.1 ≠ xy.2 ∧ H xy.1 = H xy.2 := by
  obtain ⟨_, hlo, hhi, hc, _⟩ := inclusion_consEval H p lo hi i h r heval
  have hm : i - lo < D'.length := by omega
  apply consFind_spec H e (hi - lo) D' (i - lo) (i - lo + 1) true p h h r hlen
    (genDom_leaf (by omega)) hc hr
  rw [← leaf_eq_mth_slice H e D' (i - lo) hm]
  exact fun h' => hbad ⟨hm, h'⟩

/-- The collision finder of theorem 10b, as a `Prop`. -/
theorem consistency_find [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α) (D : List ByteArray)
    (hacc : verifyConsistency H e p n root lo hi h = true)
    (hD : D.length = n) (hroot : root = mth H e D)
    (hbad : h ≠ mth H e (slice D lo hi)) :
    ∃ xy, consFind H e lo hi D true p h = some xy ∧ xy.1 ≠ xy.2 ∧ H xy.1 = H xy.2 := by
  obtain ⟨hv, hn⟩ := verifyConsistency_pre' H e p n root lo hi h hacc
  by_cases heq : lo = hi
  · exfalso
    subst heq
    simp only [verifyConsistency, hv, hn, and_self, not_true_eq_false, ↓reduceIte,
      decide_eq_true_eq] at hacc
    apply hbad
    rw [hacc.2, show slice D lo lo = [] by simp [slice], mth_nil]
  have hlt : lo < hi := Nat.lt_of_le_of_ne hv.1 heq
  obtain ⟨_, _, _, hev⟩ := verifyConsistency_accepts H e p n root lo hi h hlt hacc
  subst hD
  exact consFind_spec H e D.length D lo hi true p h h root rfl (genDom_of_valid hv hn hlt) hev
    hroot hbad

end Tlog
