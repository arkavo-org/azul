import Tlog.Proofs.Generator

/-!
# `consEval`: lengths, and soundness by collision finding

`consFind_spec`: if `consEval` reconstructs `MTH(D)` as the tree hash but
not `MTH(D[lo:hi])` as the subtree hash, then `consFind` returns two
distinct hash inputs with the same hash. Under an injective `H` this is
impossible, which gives the soundness theorems.
-/

namespace Tlog

variable {α : Type}

theorem eq_nil_or_append_singleton {β : Type} (p : List β) : p = [] ∨ ∃ q x, p = q ++ [x] := by
  rcases List.eq_nil_or_concat p with h | ⟨q, x, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, x, by rw [h, List.concat_eq_append]⟩

theorem consFind_split [DecidableEq α] (H : HashInput α → α) (e : α) (lo hi : Nat)
    (D : List ByteArray) (b : Bool) (q : List α) (x h : α) (hw : ¬ (lo = 0 ∧ hi = D.length))
    (h2 : 2 ≤ D.length) :
    consFind H e lo hi D b (q ++ [x]) h =
      let k := largestPow2Lt D.length
      let check (a b : HashInput α) (rest : Option (HashInput α × HashInput α)) :=
        if a ≠ b ∧ H a = H b then some (a, b) else rest
      let expected : HashInput α := .node (mth H e (D.take k)) (mth H e (D.drop k))
      if hi ≤ k then
        match consEval H lo hi k b q h with
        | none => none
        | some r => check (.node r.2 x) expected (consFind H e lo hi (D.take k) b q h)
      else if k ≤ lo then
        match consEval H (lo - k) (hi - k) (D.length - k) b q h with
        | none => none
        | some r => check (.node x r.2) expected
            (consFind H e (lo - k) (hi - k) (D.drop k) b q h)
      else
        match consEval H 0 (hi - k) (D.length - k) false q h with
        | none => none
        | some r => check (.node x r.2) expected
            (consFind H e 0 (hi - k) (D.drop k) false q h) := by
  rw [consFind.eq_def]
  have h1 : ¬ D.length ≤ 1 := by omega
  simp only [hw, h1, ↓reduceIte, ↓reduceDIte, List.getLast?_concat, List.dropLast_concat]
  rfl

/-- The `check` step of `consFind`: either it reports a collision, or the two
inputs are equal. -/
theorem check_spec [DecidableEq α] (H : HashInput α → α) (a b : HashInput α)
    (rest : Option (HashInput α × HashInput α)) (hab : H a = H b) :
    (a ≠ b ∧ (if a ≠ b ∧ H a = H b then some (a, b) else rest) = some (a, b)) ∨
      (a = b ∧ (if a ≠ b ∧ H a = H b then some (a, b) else rest) = rest) := by
  by_cases h : a = b
  · right; simp [h]
  · left; simp [h, hab]

theorem consFind_spec [DecidableEq α] (H : HashInput α → α) (e : α) :
    ∀ (N : Nat) (D : List ByteArray) (lo hi : Nat) (b : Bool) (p : List α) (h fr sr : α),
      D.length = N → GenDom lo hi N b → consEval H lo hi N b p h = some (fr, sr) →
      sr = mth H e D → fr ≠ mth H e (slice D lo hi) →
      ∃ xy, consFind H e lo hi D b p h = some xy ∧ xy.1 ≠ xy.2 ∧ H xy.1 = H xy.2 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro D lo hi b p h fr sr hN hd hev hsr hfr
  by_cases hw : lo = 0 ∧ hi = N
  · exfalso
    obtain ⟨rfl, rfl⟩ := hw
    rw [← hN, slice_zero_length] at hfr
    cases b
    · rcases p with _ | ⟨c, _ | ⟨_, _⟩⟩
      · rw [consEval_whole_false_ne H _ _ h (by simp)] at hev; cases hev
      · rw [consEval_whole_false_single] at hev
        simp only [Option.some.injEq, Prod.mk.injEq] at hev
        exact hfr (hev.1.symm.trans (hev.2.trans hsr))
      · rw [consEval_whole_false_ne H _ _ h (by simp)] at hev; cases hev
    · rw [consEval_whole_true] at hev
      split at hev
      · simp only [Option.some.injEq, Prod.mk.injEq] at hev
        exact hfr (hev.1.symm.trans (hev.2.trans hsr))
      · cases hev
  have h2 := hd.two_le hw
  have hb := largestPow2Lt_bounds h2
  have hpos := largestPow2Lt_pos N
  rcases eq_nil_or_append_singleton p with rfl | ⟨q, x, rfl⟩
  · rw [consEval_nil H _ _ _ _ _ hw] at hev; cases hev
  have hmth := mth_split H e D (by omega)
  rw [hN] at hmth
  rw [consEval_split H lo hi N b q x h hw h2] at hev
  rw [consFind_split H e lo hi D b q x h (by rw [hN]; exact hw) (by omega), hN]
  simp only at hev ⊢
  split at hev
  · rename_i hk
    simp only [hk, ↓reduceIte]
    obtain ⟨⟨fr', sr'⟩, hc, hr⟩ := Option.map_eq_some_iff.1 hev
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [hc]
    simp only
    rcases check_spec H (.node sr' x) (.node (mth H e (D.take (largestPow2Lt N)))
        (mth H e (D.drop (largestPow2Lt N)))) (consFind H e lo hi (D.take (largestPow2Lt N)) b q h)
        (by rw [hsr, hmth]) with ⟨hne, hch⟩ | ⟨heq, hch⟩
    · exact ⟨_, hch, hne, by rw [hsr, hmth]⟩
    · rw [hch]
      simp only [HashInput.node.injEq] at heq
      exact ih _ hb.1 (D.take (largestPow2Lt N)) lo hi b q h fr' sr' (by simp; omega)
        (hd.left hk) hc heq.1 (by rw [slice_take D lo hi _ hk]; exact hfr)
  · rename_i hk1
    simp only [hk1, ↓reduceIte]
    split at hev
    · rename_i hk2
      simp only [hk2, ↓reduceIte]
      obtain ⟨⟨fr', sr'⟩, hc, hr⟩ := Option.map_eq_some_iff.1 hev
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hc]
      simp only
      rcases check_spec H (.node x sr') (.node (mth H e (D.take (largestPow2Lt N)))
          (mth H e (D.drop (largestPow2Lt N))))
          (consFind H e (lo - largestPow2Lt N) (hi - largestPow2Lt N) (D.drop (largestPow2Lt N))
            b q h)
          (by rw [hsr, hmth]) with ⟨hne, hch⟩ | ⟨heq, hch⟩
      · exact ⟨_, hch, hne, by rw [hsr, hmth]⟩
      · rw [hch]
        simp only [HashInput.node.injEq] at heq
        exact ih (N - largestPow2Lt N) (by omega) (D.drop (largestPow2Lt N)) _ _ b q h fr' sr'
          (by simp; omega) (hd.right h2 hk2) hc heq.2
          (by rw [slice_drop D lo hi _ hk2]; exact hfr)
    · rename_i hk2
      simp only [hk2, ↓reduceIte]
      have hlo := hd.straddle_lo h2 hk1 hk2
      subst hlo
      obtain ⟨⟨fr', sr'⟩, hc, hr⟩ := Option.map_eq_some_iff.1 hev
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hc]
      simp only
      rcases check_spec H (.node x sr') (.node (mth H e (D.take (largestPow2Lt N)))
          (mth H e (D.drop (largestPow2Lt N))))
          (consFind H e 0 (hi - largestPow2Lt N) (D.drop (largestPow2Lt N)) false q h)
          (by rw [hsr, hmth]) with ⟨hne, hch⟩ | ⟨heq, hch⟩
      · exact ⟨_, hch, hne, by rw [hsr, hmth]⟩
      · rw [hch]
        simp only [HashInput.node.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hhi := hd.2.1
        refine ih (N - largestPow2Lt N) (by omega) (D.drop (largestPow2Lt N)) _ _ false q h fr'
          _ (by simp; omega) (hd.straddle hk1) hc rfl ?_
        intro hfr'
        apply hfr
        rw [hfr', slice_zero D hi, mth_take_straddle H e D hi (by omega) (by rw [hN]; omega)
          (by omega), hN]

/-- Soundness of `consEval` under an injective hash. -/
theorem consEval_sound (H : HashInput α → α) (e : α) (hinj : Function.Injective H)
    (D : List ByteArray) (lo hi : Nat) (b : Bool) (p : List α) (h fr sr : α)
    (hd : GenDom lo hi D.length b) (hev : consEval H lo hi D.length b p h = some (fr, sr))
    (hsr : sr = mth H e D) : fr = mth H e (slice D lo hi) := by
  classical
  apply Classical.byContradiction
  intro hfr
  obtain ⟨xy, _, hne, heq⟩ := consFind_spec H e _ D lo hi b p h fr sr rfl hd hev hsr hfr
  exact hne (hinj heq)

theorem consEval_length (H : HashInput α → α) :
    ∀ (M : Nat) (lo hi : Nat) (b : Bool) (p : List α) (h : α) (r : α × α),
      consEval H lo hi M b p h = some r → p.length = consLen lo hi M b := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
  intro lo hi b p h r hev
  by_cases hw : lo = 0 ∧ hi = M
  · obtain ⟨rfl, rfl⟩ := hw
    rw [consLen_whole]
    cases b
    · rcases p with _ | ⟨c, _ | ⟨_, _⟩⟩
      · rw [consEval_whole_false_ne H _ _ h (by simp)] at hev; cases hev
      · rfl
      · rw [consEval_whole_false_ne H _ _ h (by simp)] at hev; cases hev
    · rw [consEval_whole_true] at hev
      split at hev
      · subst_vars; rfl
      · cases hev
  by_cases h1 : M ≤ 1
  · rw [consEval_small H lo hi M b p h hw h1] at hev; cases hev
  have h2 : 2 ≤ M := by omega
  have hb := largestPow2Lt_bounds h2
  rcases eq_nil_or_append_singleton p with rfl | ⟨q, x, rfl⟩
  · rw [consEval_nil H _ _ _ _ _ hw] at hev; cases hev
  rw [consEval_split H lo hi M b q x h hw h2] at hev
  rw [consLen_split lo hi M b hw h2, List.length_append, List.length_singleton]
  simp only at hev ⊢
  split at hev
  · rename_i hk
    obtain ⟨_, hc, _⟩ := Option.map_eq_some_iff.1 hev
    rw [ih _ hb.1 _ _ _ _ _ _ hc]
    simp only [hk, ↓reduceIte]
  · rename_i hk1
    split at hev
    · rename_i hk2
      obtain ⟨_, hc, _⟩ := Option.map_eq_some_iff.1 hev
      rw [ih (M - largestPow2Lt M) (by omega) _ _ _ _ _ _ hc]
      simp only [hk1, hk2, ↓reduceIte]
    · rename_i hk2
      obtain ⟨_, hc, _⟩ := Option.map_eq_some_iff.1 hev
      rw [ih (M - largestPow2Lt M) (by omega) _ _ _ _ _ _ hc]
      simp only [hk1, hk2, ↓reduceIte]

theorem consEval_isSome (H : HashInput α → α) :
    ∀ (M : Nat) (lo hi : Nat) (b : Bool) (p : List α) (h : α),
      GenDom lo hi M b → p.length = consLen lo hi M b → ∃ r, consEval H lo hi M b p h = some r := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
  intro lo hi b p h hd hlen
  by_cases hw : lo = 0 ∧ hi = M
  · obtain ⟨rfl, rfl⟩ := hw
    rw [consLen_whole] at hlen
    cases b
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hlen)
      exact ⟨_, consEval_whole_false_single H _ c h⟩
    · have : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst this
      exact ⟨(h, h), by rw [consEval_whole_true]; simp⟩
  have h2 := hd.two_le hw
  have hb := largestPow2Lt_bounds h2
  rw [consLen_split lo hi M b hw h2] at hlen
  rcases eq_nil_or_append_singleton p with rfl | ⟨q, x, rfl⟩
  · simp only [List.length_nil] at hlen; split at hlen <;> (try split at hlen) <;> omega
  rw [consEval_split H lo hi M b q x h hw h2]
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  split
  · rename_i hk
    simp only [hk, ↓reduceIte] at hlen
    obtain ⟨r, hr⟩ := ih _ hb.1 lo hi b q h (hd.left hk) (by omega)
    exact ⟨_, by rw [hr]; rfl⟩
  · rename_i hk1
    simp only [hk1, ↓reduceIte] at hlen
    split
    · rename_i hk2
      simp only [hk2, ↓reduceIte] at hlen
      obtain ⟨r, hr⟩ := ih (M - largestPow2Lt M) (by omega) _ _ b q h (hd.right h2 hk2) (by omega)
      exact ⟨_, by rw [hr]; rfl⟩
    · rename_i hk2
      simp only [hk2, ↓reduceIte] at hlen
      obtain ⟨r, hr⟩ := ih (M - largestPow2Lt M) (by omega) _ _ false q h (hd.straddle hk1)
        (by omega)
      exact ⟨_, by rw [hr]; rfl⟩

end Tlog
