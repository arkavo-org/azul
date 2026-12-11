import Tlog.Proofs.Main
import Tlog.Classic

/-!
# RFC 9162 procedures (theorem 7)

The literal RFC 9162 procedures agree with the PLANTS-09 ones on the RFC's
domain:

* `PROOF(m, D_n) = SUBTREE_PROOF(0, m, D_n)` for `0 < m ≤ n`;
* §2.1.3.2 is §4.3.3 on `[0, n)`, on every input;
* §2.1.4.2 is §4.4.3 on `[0, m)`, for `0 < m < n`.
-/

namespace Tlog

variable {α : Type}

theorem rfcSubproof_eq (H : HashInput α → α) (e : α) :
    ∀ (N : Nat) (D : List ByteArray) (m : Nat) (b : Bool), D.length = N → 0 < m → m ≤ N →
      rfcSubproof H e m D b = subtreeSubproof H e 0 m D b := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro D m b hN h0 hm
  by_cases hw : m = D.length
  · subst hw
    rw [rfcSubproof, subtreeSubproof_whole]
    simp
  have h2 : 2 ≤ D.length := by omega
  have hb := largestPow2Lt_bounds h2
  have hpos := largestPow2Lt_pos D.length
  rw [rfcSubproof, subtreeSubproof_split H e 0 m D b (by omega) h2]
  have h1 : ¬ D.length ≤ 1 := by omega
  simp only [hw, h1, ↓reduceIte, ↓reduceDIte]
  rw [hN] at hb hpos ⊢
  by_cases hk : m ≤ largestPow2Lt N
  · simp only [hk, ↓reduceIte]
    rw [ih _ hb.1 _ m b (by simp; omega) h0 hk]
  · have hk0 : ¬ largestPow2Lt N ≤ 0 := by omega
    simp only [hk, hk0, ↓reduceIte]
    rw [ih (N - largestPow2Lt N) (by omega) _ _ false (by simp; omega) (by omega) (by omega)]

theorem evalLoop_eq_rfc (H : HashInput α → α) :
    ∀ (p : List α) (fn sn : Nat) (r : α),
      evalLoop H p fn sn r = (rfcInclLoop H p fn sn r).bind fun s => if s.1 = 0 then some s.2 else none := by
  intro p
  induction p with
  | nil => intro fn sn r; simp [evalLoop, rfcInclLoop]
  | cons c cs ih =>
    intro fn sn r
    simp only [evalLoop, rfcInclLoop]
    split
    · rfl
    split
    · exact ih _ _ _
    · exact ih _ _ _

theorem rfcVerifyInclusion_eq' [DecidableEq α] (H : HashInput α → α) (p : List α)
    (n : Nat) (root : α) (i : Nat) (h : α) :
    rfcVerifyInclusion H i n h p root = verifyInclusionProof H p n root i h := by
  simp only [rfcVerifyInclusion, verifyInclusionProof, verifyInclusion, evaluateInclusion]
  by_cases hi : i < n
  · have hpre : Valid 0 n ∧ 0 ≤ i ∧ i < n := ⟨valid_zero n, Nat.zero_le _, hi⟩
    simp only [show ¬ i ≥ n by omega, ↓reduceIte, hpre, and_self, Nat.sub_zero,
      evalLoop_eq_rfc]
    cases rfcInclLoop H p i (n - 1) h with
    | none => rfl
    | some s =>
      obtain ⟨sn, r⟩ := s
      by_cases hs : sn = 0
      · simp [hs, eq_comm]
      · simp [hs]
  · have hpre : ¬ (Valid 0 n ∧ 0 ≤ i ∧ i < n) := fun h => hi h.2.2
    simp only [show i ≥ n by omega, ↓reduceIte, hpre]

theorem shiftWhileLsbNe_zero : ∀ (s t : Nat),
    shiftWhileLsbNe 0 s t = (0, (shiftWhileLsb s t).1, (shiftWhileLsb s t).2) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
  intro t
  rw [shiftWhileLsbNe, shiftWhileLsb]
  by_cases hl : lsb s = true
  · have hs : s ≠ 0 := by rintro rfl; simp [lsb] at hl
    have : ¬ (0 = s ∨ (!lsb s) = true) := by simp [hl]; omega
    rw [ite_eq_right this, ite_eq_left hl, ih (s / 2) (by omega)]
  · have : (0 = s ∨ (!lsb s) = true) := by simp at hl; simp [hl]
    rw [ite_eq_left this, ite_eq_right hl]

theorem shiftUntilLsbSn_zero : ∀ (s t : Nat),
    shiftUntilLsbSn 0 s t = (0, (shiftUntilLsb s t).1, (shiftUntilLsb s t).2) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
  intro t
  rw [shiftUntilLsbSn, shiftUntilLsb]
  split
  · rfl
  · rename_i h
    rw [ih (s / 2) (by simp at h; omega)]

theorem consLoop_zero_eq_rfc (H : HashInput α → α) :
    ∀ (cs : List α) (s t : Nat) (fr sr : α),
      consLoop H cs 0 s t fr sr = rfcConsLoop H cs s t fr sr := by
  intro cs
  induction cs with
  | nil => intro s t fr sr; rfl
  | cons c cs ih =>
    intro s t fr sr
    simp only [consLoop, rfcConsLoop]
    split
    · rfl
    split
    · rename_i ht hc
      have hs : 0 < s := by
        apply Nat.pos_of_ne_zero; rintro rfl
        rcases hc with hc | hc
        · simp [lsb] at hc
        · exact ht hc.symm
      simp only [hs, ↓reduceIte]
      rw [shiftUntilLsbSn_zero]
      simp only [Nat.zero_div]
      exact ih _ _ _ _
    · exact ih _ _ _ _

/-- `shiftWhileLsb x y` shifts by the number `T` of trailing ones of `x`. -/
theorem shiftWhileLsb_spec : ∀ (x y : Nat), ∃ T, shiftWhileLsb x y = (x / 2 ^ T, y / 2 ^ T) ∧
    x % 2 ^ T = 2 ^ T - 1 ∧ (x / 2 ^ T) % 2 = 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
  intro y
  rw [shiftWhileLsb]
  by_cases hl : lsb x = true
  · rw [ite_eq_left hl]
    have hx : x % 2 = 1 := (lsb_iff x).1 hl
    obtain ⟨T, hT, hmod, hev⟩ := ih (x / 2) (by omega) (y / 2)
    refine ⟨T + 1, ?_, ?_, ?_⟩
    · rw [hT, div_two_div_two_pow, div_two_div_two_pow]
    · have hq := Nat.div_add_mod (x / 2) (2 ^ T)
      rw [hmod] at hq
      have hpos := Nat.two_pow_pos T
      have : x = 2 ^ (T + 1) * (x / 2 / 2 ^ T) + (2 ^ (T + 1) - 1) := by
        rw [two_pow_succ']
        have : 2 * 2 ^ T * (x / 2 / 2 ^ T) = 2 * (2 ^ T * (x / 2 / 2 ^ T)) := Nat.mul_assoc _ _ _
        omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (T + 1); omega)]
    · rw [← div_two_div_two_pow]; exact hev
  · rw [ite_eq_right hl]
    refine ⟨0, by simp, by simp [Nat.mod_one], ?_⟩
    simp only [Nat.pow_zero, Nat.div_one]
    simp only [lsb, beq_iff_eq] at hl
    omega

theorem shiftWhileLsb_fst_eq_zero (x y : Nat) (hxy : x < y) :
    ((shiftWhileLsb x y).1 = 0 ↔ IsPow2 (x + 1)) ∧
      ((shiftWhileLsb x y).1 = 0 → (shiftWhileLsb x y).2 ≠ 0) := by
  obtain ⟨T, hT, hmod, hev⟩ := shiftWhileLsb_spec x y
  rw [hT]
  simp only
  have hpos := Nat.two_pow_pos T
  refine ⟨⟨fun h0 => ?_, fun ⟨j, hj⟩ => ?_⟩, fun h0 => ?_⟩
  · have : x < 2 ^ T := (Nat.div_eq_zero_iff_lt hpos).1 h0
    rw [Nat.mod_eq_of_lt this] at hmod
    exact ⟨T, by omega⟩
  · -- bit `T` of `x = 2^j - 1` is clear, so `T ≥ j`.
    have hx : x = 2 ^ j - 1 := by omega
    have hbit : x.testBit T = false := by
      rw [← lsb_div_two_pow, lsb_eq_false_iff]; exact hev
    rw [hx, Nat.testBit_two_pow_sub_one] at hbit
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hbit
    have : 2 ^ j ≤ 2 ^ T := two_pow_le_two_pow_iff.2 hbit
    exact Nat.div_eq_of_lt (by omega)
  · have : x < 2 ^ T := (Nat.div_eq_zero_iff_lt hpos).1 h0
    rw [Nat.mod_eq_of_lt this] at hmod
    have : 2 ^ T ≤ y := by omega
    have := (Nat.le_div_iff_mul_le hpos).2 (show 1 * 2 ^ T ≤ y by omega)
    omega

theorem rfcVerifyConsistency_eq' [DecidableEq α] (H : HashInput α → α) (e : α)
    (p : List α) (m n : Nat) (mh root : α) (h0 : 0 < m) (hmn : m < n) :
    rfcVerifyConsistency H m n mh root p = verifyConsistencyProof H e p n root m mh := by
  unfold verifyConsistencyProof
  rw [verifyConsistency_eq_initLoop H e p n root 0 m mh (valid_zero m) (by omega) (by omega)]
  have htr : truncate 0 m n = (0, (shiftWhileLsb (m - 1) (n - 1)).1,
      (shiftWhileLsb (m - 1) (n - 1)).2) := by
    unfold truncate
    rw [ite_eq_right (by omega), shiftWhileLsbNe_zero]
  rw [htr]
  obtain ⟨hpow, hpos⟩ := shiftWhileLsb_fst_eq_zero (m - 1) (n - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at hpow
  unfold rfcVerifyConsistency
  generalize shiftWhileLsb (m - 1) (n - 1) = S at hpow hpos ⊢
  obtain ⟨s, t⟩ := S
  simp only at hpow hpos ⊢
  cases p with
  | nil =>
    simp only [↓reduceIte]
    by_cases hs : s = 0
    · subst hs
      simp [initLoop, consLoop, hpos rfl]
    · simp [initLoop, Ne.symm hs]
  | cons c cs =>
    simp only [reduceCtorEq, ↓reduceIte]
    by_cases hs : s = 0
    · subst hs
      have hp : IsPow2 m := hpow.1 rfl
      simp only [hp, ↓reduceIte]
      rw [initLoop_eq, consLoop_zero_eq_rfc]
      generalize rfcConsLoop H (c :: cs) 0 t mh mh = R
      rcases R with _ | ⟨_, _, _⟩
      · rfl
      · simp only [decide_eq_decide]
        exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨c, a, b⟩ => ⟨a, b, c⟩⟩
    · have hp : ¬ IsPow2 m := fun h => hs (hpow.2 h)
      simp only [hp, ↓reduceIte]
      rw [initLoop_ne H c cs 0 s t mh (Ne.symm hs), consLoop_zero_eq_rfc]
      generalize rfcConsLoop H cs s t c c = R
      rcases R with _ | ⟨_, _, _⟩
      · rfl
      · simp only [decide_eq_decide]
        exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨c, a, b⟩ => ⟨a, b, c⟩⟩

end Tlog
