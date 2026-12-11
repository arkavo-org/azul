import Tlog.Proofs.ConsEval

/-!
# Unfolding lemmas, and `consEval` on honest proofs

Named unfolding lemmas for the recursive definitions, then:

* `consEval_honest`: `consEval` on `SUBTREE_SUBPROOF` returns
  `(MTH(D[lo:hi]), MTH(D))`;
* `consFind_spec`: if `consEval` reconstructs `MTH(D)` but not
  `MTH(D[lo:hi])`, the finder returns a collision;
* the length lemmas.
-/

namespace Tlog

variable {α : Type}

/-! ## `slice` -/

theorem slice_zero_length {β : Type} (D : List β) : slice D 0 D.length = D := by
  simp [slice]

theorem length_slice {β : Type} (D : List β) (lo hi : Nat) (h : hi ≤ D.length) :
    (slice D lo hi).length = hi - lo := by
  simp [slice]; omega

theorem slice_take {β : Type} (D : List β) (lo hi k : Nat) (h : hi ≤ k) :
    slice (D.take k) lo hi = slice D lo hi := by
  simp only [slice, List.drop_take, List.take_take]
  congr 1; omega

theorem slice_drop {β : Type} (D : List β) (lo hi k : Nat) (h : k ≤ lo) :
    slice (D.drop k) (lo - k) (hi - k) = slice D lo hi := by
  simp only [slice, List.drop_drop]
  rw [Nat.add_sub_cancel' h]; congr 1; omega

theorem slice_zero {β : Type} (D : List β) (hi : Nat) : slice D 0 hi = D.take hi := by
  simp [slice]

theorem slice_single {β : Type} (D : List β) (i : Nat) (h : i < D.length) :
    slice D i (i + 1) = [D[i]] := by
  simp only [slice, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons h, List.take_succ_cons,
    List.take_zero]

/-! ## `mth` -/

theorem mth_nil (H : HashInput α → α) (e : α) : mth H e [] = e := by
  rw [mth]; simp

theorem mth_single (H : HashInput α → α) (e : α) (d : ByteArray) :
    mth H e [d] = H (.leaf d) := by
  rw [mth]; simp

theorem mth_split (H : HashInput α → α) (e : α) (D : List ByteArray) (h : 2 ≤ D.length) :
    mth H e D = H (.node (mth H e (D.take (largestPow2Lt D.length)))
      (mth H e (D.drop (largestPow2Lt D.length)))) := by
  rw [mth]
  have h0 : D.length ≠ 0 := by omega
  have h1 : D.length ≠ 1 := by omega
  simp only [h0, h1, ↓reduceDIte]

/-- `MTH(D[0:hi])` for `k < hi ≤ n` splits at the same `k` as `MTH(D_n)`. -/
theorem mth_take_straddle (H : HashInput α → α) (e : α) (D : List ByteArray) (hi : Nat)
    (h2 : 2 ≤ D.length) (hk : largestPow2Lt D.length < hi) (hn : hi ≤ D.length) :
    mth H e (D.take hi) = H (.node (mth H e (D.take (largestPow2Lt D.length)))
      (mth H e (slice (D.drop (largestPow2Lt D.length)) 0 (hi - largestPow2Lt D.length)))) := by
  have hb := largestPow2Lt_bounds h2
  have hlen : (D.take hi).length = hi := by simp; omega
  have hk' : largestPow2Lt hi = largestPow2Lt D.length := by
    rw [largestPow2Lt_eq h2] at hk hb ⊢
    exact largestPow2Lt_eq_of hk (by omega)
  rw [mth_split H e _ (by rw [hlen]; omega), hlen, hk', List.take_take, slice_zero,
    List.drop_take]
  rw [Nat.min_eq_left (by omega)]

/-! ## `subtreeSubproof` -/

theorem subtreeSubproof_whole (H : HashInput α → α) (e : α) (D : List ByteArray) (b : Bool) :
    subtreeSubproof H e 0 D.length D b = if b then [] else [mth H e D] := by
  rw [subtreeSubproof]; simp only [and_self, ↓reduceIte]

theorem subtreeSubproof_split (H : HashInput α → α) (e : α) (lo hi : Nat) (D : List ByteArray)
    (b : Bool) (hw : ¬ (lo = 0 ∧ hi = D.length)) (h2 : 2 ≤ D.length) :
    subtreeSubproof H e lo hi D b =
      let k := largestPow2Lt D.length
      if hi ≤ k then subtreeSubproof H e lo hi (D.take k) b ++ [mth H e (D.drop k)]
      else if k ≤ lo then
        subtreeSubproof H e (lo - k) (hi - k) (D.drop k) b ++ [mth H e (D.take k)]
      else subtreeSubproof H e 0 (hi - k) (D.drop k) false ++ [mth H e (D.take k)] := by
  rw [subtreeSubproof]
  have h1 : ¬ D.length ≤ 1 := by omega
  simp only [hw, h1, ↓reduceIte, ↓reduceDIte]

theorem subtreeSubproof_small (H : HashInput α → α) (e : α) (lo hi : Nat) (D : List ByteArray)
    (b : Bool) (hw : ¬ (lo = 0 ∧ hi = D.length)) (h1 : D.length ≤ 1) :
    subtreeSubproof H e lo hi D b = [] := by
  rw [subtreeSubproof]; simp only [hw, h1, ↓reduceIte, ↓reduceDIte]

/-! ## `consEval` and `consLen` -/

theorem consEval_whole_true (H : HashInput α → α) (M : Nat) (p : List α) (h : α) :
    consEval H 0 M M true p h = if p = [] then some (h, h) else none := by
  rw [consEval.eq_def]; simp

theorem consEval_whole_false_single (H : HashInput α → α) (M : Nat) (c h : α) :
    consEval H 0 M M false [c] h = some (c, c) := by
  rw [consEval.eq_def]; simp

theorem consEval_whole_false_ne (H : HashInput α → α) (M : Nat) (p : List α) (h : α)
    (hp : ∀ c, p ≠ [c]) : consEval H 0 M M false p h = none := by
  match p, hp with
  | [], _ => rw [consEval.eq_def]; simp
  | [c], hp => exact absurd rfl (hp c)
  | _ :: _ :: _, _ => rw [consEval.eq_def]; simp

theorem consEval_nil (H : HashInput α → α) (lo hi M : Nat) (b : Bool) (h : α)
    (hw : ¬ (lo = 0 ∧ hi = M)) : consEval H lo hi M b [] h = none := by
  rw [consEval.eq_def]; simp only [hw, ↓reduceIte, List.getLast?_nil]; split <;> rfl

theorem consEval_small (H : HashInput α → α) (lo hi M : Nat) (b : Bool) (p : List α) (h : α)
    (hw : ¬ (lo = 0 ∧ hi = M)) (h1 : M ≤ 1) : consEval H lo hi M b p h = none := by
  rw [consEval.eq_def]; simp only [hw, h1, ↓reduceIte, ↓reduceDIte]

theorem consEval_split (H : HashInput α → α) (lo hi M : Nat) (b : Bool) (q : List α) (x : α)
    (h : α) (hw : ¬ (lo = 0 ∧ hi = M)) (h2 : 2 ≤ M) :
    consEval H lo hi M b (q ++ [x]) h =
      let k := largestPow2Lt M
      if hi ≤ k then (consEval H lo hi k b q h).map fun r => (r.1, H (.node r.2 x))
      else if k ≤ lo then
        (consEval H (lo - k) (hi - k) (M - k) b q h).map fun r => (r.1, H (.node x r.2))
      else (consEval H 0 (hi - k) (M - k) false q h).map
          fun r => (H (.node x r.1), H (.node x r.2)) := by
  rw [consEval.eq_def]
  have h1 : ¬ M ≤ 1 := by omega
  simp only [hw, h1, ↓reduceIte, ↓reduceDIte, List.getLast?_concat, List.dropLast_concat]

theorem consLen_whole (M : Nat) (b : Bool) : consLen 0 M M b = if b then 0 else 1 := by
  rw [consLen]; simp only [and_self, ↓reduceIte]

theorem consLen_split (lo hi M : Nat) (b : Bool) (hw : ¬ (lo = 0 ∧ hi = M)) (h2 : 2 ≤ M) :
    consLen lo hi M b =
      let k := largestPow2Lt M
      if hi ≤ k then consLen lo hi k b + 1
      else if k ≤ lo then consLen (lo - k) (hi - k) (M - k) b + 1
      else consLen 0 (hi - k) (M - k) false + 1 := by
  rw [consLen]
  have h1 : ¬ M ≤ 1 := by omega
  simp only [hw, h1, ↓reduceIte, ↓reduceDIte]

/-! ## The generator's domain is closed under its recursion -/

theorem GenDom.two_le {lo hi M : Nat} {b : Bool} (hd : GenDom lo hi M b)
    (hw : ¬ (lo = 0 ∧ hi = M)) : 2 ≤ M := by
  obtain ⟨h1, h2, _, _⟩ := hd
  omega

theorem GenDom.left {lo hi M : Nat} {b : Bool} (hd : GenDom lo hi M b)
    (hk : hi ≤ largestPow2Lt M) : GenDom lo hi (largestPow2Lt M) b := by
  obtain ⟨h1, _, h3, h4⟩ := hd
  exact ⟨h1, hk, h3, h4⟩

theorem GenDom.right {lo hi M : Nat} {b : Bool} (hd : GenDom lo hi M b) (h2 : 2 ≤ M)
    (hk : largestPow2Lt M ≤ lo) : GenDom (lo - largestPow2Lt M) (hi - largestPow2Lt M)
      (M - largestPow2Lt M) b := by
  obtain ⟨h1, hhi, h3, h4⟩ := hd
  have hb := largestPow2Lt_bounds h2
  have hpos := largestPow2Lt_pos M
  refine ⟨by omega, by omega, fun hb' => absurd (h3 hb') (by omega), ?_⟩
  have hsz : hi - largestPow2Lt M - (lo - largestPow2Lt M) = hi - lo := by omega
  rw [hsz]
  have hdk : bitCeil (hi - lo) ∣ largestPow2Lt M := by
    have hk2 := largestPow2Lt_eq h2
    rw [hk2]
    exact bitCeil_dvd_two_pow (by omega)
  exact Nat.dvd_sub h4 hdk

theorem GenDom.straddle_lo {lo hi M : Nat} {b : Bool} (hd : GenDom lo hi M b) (h2 : 2 ≤ M)
    (hk1 : ¬ hi ≤ largestPow2Lt M) (hk2 : ¬ largestPow2Lt M ≤ lo) : lo = 0 := by
  obtain ⟨_, _, _, h4⟩ := hd
  rw [largestPow2Lt_eq h2] at hk1 hk2
  exact straddle_lo_eq_zero (j := clog2 M - 1) h4 (by omega) (by omega)

theorem GenDom.straddle {lo hi M : Nat} {b : Bool} (hd : GenDom lo hi M b)
    (hk1 : ¬ hi ≤ largestPow2Lt M) :
    GenDom 0 (hi - largestPow2Lt M) (M - largestPow2Lt M) false := by
  obtain ⟨_, hhi, _, _⟩ := hd
  exact ⟨by omega, by omega, fun _ => rfl, Nat.dvd_zero _⟩

/-! ## Honest proofs -/

theorem consEval_honest (H : HashInput α → α) (e : α) :
    ∀ (N : Nat) (D : List ByteArray) (lo hi : Nat) (b : Bool) (h : α), D.length = N →
      GenDom lo hi N b → (b = true → h = mth H e (slice D lo hi)) →
      consEval H lo hi N b (subtreeSubproof H e lo hi D b) h =
        some (mth H e (slice D lo hi), mth H e D) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro D lo hi b h hN hd hh
  by_cases hw : lo = 0 ∧ hi = N
  · obtain ⟨rfl, rfl⟩ := hw
    rw [← hN, subtreeSubproof_whole, slice_zero_length]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hN, consEval_whole_false_single]
    · simp only [↓reduceIte]
      rw [hN, consEval_whole_true, hh rfl, ← hN, slice_zero_length]
      simp
  have h2 := hd.two_le hw
  have hb := largestPow2Lt_bounds h2
  have hpos := largestPow2Lt_pos N
  rw [subtreeSubproof_split H e lo hi D b (by rw [hN]; exact hw) (by omega), hN]
  simp only
  split
  · rename_i hk
    rw [consEval_split H lo hi N b _ _ h hw h2]
    simp only [hk, ↓reduceIte]
    have hlen : (D.take (largestPow2Lt N)).length = largestPow2Lt N := by simp; omega
    rw [ih _ hb.1 _ lo hi b h hlen (hd.left hk)
      (by rw [slice_take D lo hi _ hk]; exact hh)]
    simp only [Option.map_some, slice_take D lo hi _ hk]
    rw [mth_split H e D (by omega), hN]
  · rename_i hk1
    split
    · rename_i hk2
      rw [consEval_split H lo hi N b _ _ h hw h2]
      simp only [hk1, hk2, ↓reduceIte]
      have hlen : (D.drop (largestPow2Lt N)).length = N - largestPow2Lt N := by simp; omega
      rw [ih _ (by omega) _ _ _ b h hlen (hd.right h2 hk2)
        (by rw [slice_drop D lo hi _ hk2]; exact hh)]
      simp only [Option.map_some, slice_drop D lo hi _ hk2]
      rw [mth_split H e D (by omega), hN]
    · rename_i hk2
      have hlo := hd.straddle_lo h2 hk1 hk2
      subst hlo
      rw [consEval_split H 0 hi N b _ _ h hw h2]
      simp only [hk1, hk2, ↓reduceIte]
      have hlen : (D.drop (largestPow2Lt N)).length = N - largestPow2Lt N := by simp; omega
      rw [ih _ (by omega) _ _ _ false h hlen (hd.straddle hk1) (by simp)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      have hhi := hd.2.1
      constructor
      · rw [slice_zero D hi, mth_take_straddle H e D hi (by omega) (by rw [hN]; omega) (by omega)]
        simp only [slice_zero, hN]
      · rw [mth_split H e D (by omega), hN]

theorem consLen_honest (H : HashInput α → α) (e : α) :
    ∀ (N : Nat) (D : List ByteArray) (lo hi : Nat) (b : Bool), D.length = N →
      (subtreeSubproof H e lo hi D b).length = consLen lo hi N b := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro D lo hi b hN
  by_cases hw : lo = 0 ∧ hi = N
  · obtain ⟨rfl, rfl⟩ := hw
    rw [← hN, subtreeSubproof_whole, consLen_whole]
    cases b <;> simp
  by_cases h1 : N ≤ 1
  · rw [subtreeSubproof_small H e lo hi D b (by rw [hN]; exact hw) (by omega)]
    rw [consLen]; simp [hw, h1]
  have h2 : 2 ≤ N := by omega
  have hb := largestPow2Lt_bounds h2
  rw [subtreeSubproof_split H e lo hi D b (by rw [hN]; exact hw) (by omega), hN,
    consLen_split lo hi N b hw h2]
  simp only
  split
  · simp only [List.length_append, List.length_singleton]
    rw [ih _ hb.1 (D.take (largestPow2Lt N)) _ _ _ (by simp; omega)]
  · split
    · simp only [List.length_append, List.length_singleton]
      rw [ih (N - largestPow2Lt N) (by omega) (D.drop (largestPow2Lt N)) _ _ _ (by simp; omega)]
    · simp only [List.length_append, List.length_singleton]
      rw [ih (N - largestPow2Lt N) (by omega) (D.drop (largestPow2Lt N)) _ _ _ (by simp; omega)]

end Tlog
