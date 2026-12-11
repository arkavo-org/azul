import Tlog.Proofs.Verify

/-!
# §4.3.2 is the leaf case of §4.4.3

`evalLoop` is the `(sn, tn, sr)` projection of `consLoop` with `fn = sn`,
so subtree inclusion proofs reuse the consistency run lemma with the target
`[i, i + 1)`. `PATH(m, D)` is `SUBTREE_PROOF(m, m + 1, D)`.
-/

namespace Tlog

variable {α : Type}

theorem path_eq_subtreeSubproof (H : HashInput α → α) (e : α) :
    ∀ (N : Nat) (D : List ByteArray) (i : Nat), D.length = N → i < N →
      subtreeSubproof H e i (i + 1) D true = path H e i D := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro D i hN hi
  by_cases hw : i = 0 ∧ i + 1 = D.length
  · obtain ⟨rfl, h1⟩ := hw
    rw [Nat.zero_add] at h1
    rw [subtreeSubproof, path]
    simp [← h1]
  have h2 : 2 ≤ D.length := by omega
  have hb := largestPow2Lt_bounds h2
  rw [subtreeSubproof_split H e i (i + 1) D true hw h2, path]
  have h1 : ¬ D.length ≤ 1 := by omega
  simp only [h1, ↓reduceDIte]
  rw [hN] at hb ⊢
  by_cases hk : i + 1 ≤ largestPow2Lt N
  · simp only [hk, ↓reduceIte, show i < largestPow2Lt N by omega]
    rw [ih _ hb.1 _ i (by simp; omega) (by omega)]
  · have hk' : largestPow2Lt N ≤ i := by omega
    simp only [hk, hk', ↓reduceIte, show ¬ i < largestPow2Lt N by omega]
    rw [show i + 1 - largestPow2Lt N = i - largestPow2Lt N + 1 by omega,
      ih (N - largestPow2Lt N) (by omega) _ _ (by simp; omega) (by omega)]

theorem evalLoop_eq_consLoop (H : HashInput α → α) (fr : α) :
    ∀ (p : List α) (x tn : Nat) (r : α),
      evalLoop H p x tn r =
        (consLoop H p x x tn fr r).bind fun s => if s.1 = 0 then some s.2.2 else none := by
  intro p
  induction p with
  | nil => intro x tn r; simp [evalLoop, consLoop]
  | cons c cs ih =>
    intro x tn r
    simp only [evalLoop, consLoop]
    split
    · rfl
    split
    · rename_i h0 h1
      have : ¬ x < x := Nat.lt_irrefl x
      simp only [this, ↓reduceIte]
      rw [shiftUntilLsbSn_diag]
      exact ih _ _ _
    · exact ih _ _ _

theorem consEval_leaf_fr (H : HashInput α → α) :
    ∀ (N m : Nat) (p : List α) (h fr sr : α),
      consEval H m (m + 1) N true p h = some (fr, sr) → fr = h := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro m p h fr sr hev
  by_cases hw : m = 0 ∧ m + 1 = N
  · obtain ⟨rfl, rfl⟩ := hw
    rw [Nat.zero_add, consEval_whole_true] at hev
    split at hev
    · simp only [Option.some.injEq, Prod.mk.injEq] at hev; exact hev.1.symm
    · cases hev
  by_cases h1 : N ≤ 1
  · rw [consEval_small H _ _ _ _ _ _ hw h1] at hev; cases hev
  have h2 : 2 ≤ N := by omega
  have hb := largestPow2Lt_bounds h2
  rcases eq_nil_or_append_singleton p with rfl | ⟨q, x, rfl⟩
  · rw [consEval_nil H _ _ _ _ _ hw] at hev; cases hev
  rw [consEval_split H _ _ _ _ q x h hw h2] at hev
  simp only at hev
  split at hev
  · obtain ⟨⟨fr', sr'⟩, hc, hr⟩ := Option.map_eq_some_iff.1 hev
    simp only [Prod.mk.injEq] at hr
    rw [← hr.1]
    exact ih _ hb.1 m q h fr' sr' hc
  · split at hev
    · rename_i hk1 hk2
      obtain ⟨⟨fr', sr'⟩, hc, hr⟩ := Option.map_eq_some_iff.1 hev
      simp only [Prod.mk.injEq] at hr
      rw [← hr.1]
      rw [show m + 1 - largestPow2Lt N = m - largestPow2Lt N + 1 by omega] at hc
      exact ih (N - largestPow2Lt N) (by omega) _ q h fr' sr' hc
    · rename_i hk1 hk2; omega

/-- The run lemma for a leaf: `consLoop` from `(m, m, N - 1)` is `consEval`
on `[m, m + 1)`. -/
theorem consLoop_leaf (H : HashInput α → α) (p : List α) (N m : Nat) (h : α) (hm : m < N)
    (hlen : p.length = consLen m (m + 1) N true) :
    consLoop H p m m (N - 1) h h = (consEval H m (m + 1) N true p h).map fun r => (0, r.1, r.2) := by
  have hb1 : bitCeil 1 = 1 := by decide
  have hrun := run H m (m + 1) (N - 1) 0 (by omega) (by omega)
    (by rw [show m + 1 - m = 1 by omega, hb1]; exact Nat.one_dvd m)
    (fun _ => by rw [show m + 1 - m = 1 by omega]; decide)
    (fun hc => absurd (Or.inl ⟨0, by omega⟩) hc)
    N 0 m true p [] h (by omega) (Nat.dvd_zero _) (by omega) (Or.inr (by omega)) (by omega)
    (fun _ => ⟨Nat.zero_le _, by omega⟩) (fun h' => by cases h') (by rw [Nat.sub_zero]; exact hlen)
  simp only [List.append_nil, Nat.pow_zero, Nat.div_one, Nat.add_sub_cancel, Nat.sub_zero] at hrun
  rw [initLoop_eq] at hrun
  rw [hrun]
  have h0 : (N - 1) / 2 ^ clog2 N = 0 := Nat.div_eq_of_lt (by have := le_two_pow_clog2 N; omega)
  cases consEval H m (m + 1) N true p h with
  | none => rfl
  | some r => simp [consLoop, h0]

theorem genDom_leaf {m N : Nat} (hm : m < N) : GenDom m (m + 1) N true :=
  ⟨by omega, by omega, fun h => absurd h (by decide), by
    rw [show m + 1 - m = 1 by omega, show bitCeil 1 = 1 by decide]; exact Nat.one_dvd m⟩

/-- §4.3.2 evaluation is `consEval` on the leaf `[i - lo, i - lo + 1)` of the
subtree, for proofs of the right length; otherwise it fails. -/
theorem evaluateInclusion_eq (H : HashInput α → α) (p : List α) (lo hi i : Nat) (h : α)
    (hv : Valid lo hi) (hlo : lo ≤ i) (hhi : i < hi) :
    evaluateInclusion H p lo hi i h =
      if p.length = consLen (i - lo) (i - lo + 1) (hi - lo) true then
        (consEval H (i - lo) (i - lo + 1) (hi - lo) true p h).map Prod.snd
      else none := by
  have hpre : Valid lo hi ∧ lo ≤ i ∧ i < hi := ⟨hv, hlo, hhi⟩
  simp only [evaluateInclusion, hpre, and_self, ↓reduceIte]
  rw [show hi - lo - 1 = (hi - lo) - 1 from rfl, evalLoop_eq_consLoop H h]
  split
  · rename_i hlen
    rw [consLoop_leaf H p (hi - lo) (i - lo) h (by omega) hlen]
    cases consEval H (i - lo) (i - lo + 1) (hi - lo) true p h with
    | none => rfl
    | some r => simp
  · rename_i hlen
    -- A proof of the wrong length is rejected: compare with one of the right length.
    cases hc : consLoop H p (i - lo) (i - lo) (hi - lo - 1) h h with
    | none => rfl
    | some s =>
      simp only [Option.bind_some]
      split
      · rename_i hs0
        exfalso
        obtain ⟨r', hr'⟩ := consEval_isSome H (hi - lo) (i - lo) (i - lo + 1) true
          (List.replicate (consLen (i - lo) (i - lo + 1) (hi - lo) true) h) h
          (genDom_leaf (by omega)) (by simp)
        have hq := consLoop_leaf H (List.replicate (consLen (i - lo) (i - lo + 1) (hi - lo) true) h)
          (hi - lo) (i - lo) h (by omega) (by simp)
        rw [hr'] at hq
        obtain ⟨s0, s1, s2⟩ := s
        simp only at hs0
        subst hs0
        have := consLoop_len_unique H _ _ _ _ _ _ _ _ _ (s1, s2) (r'.1, r'.2) hc hq
        simp at this
        exact hlen this
      · rfl

end Tlog
