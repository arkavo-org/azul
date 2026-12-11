import Tlog.Proofs.Run

/-!
# Steps 3 to 5 of §4.4.3: truncation

`truncate lo hi n` is the state `(lo, hi - 1, n - 1)` shifted right `t`
times, where `t` is the level of the lowest node that the proof starts
from:

* if `[lo, hi)` is a node (full, or ending at `n`), `t = log2 BIT_CEIL(hi - lo)`;
* otherwise `t` is the lowest set bit of `hi - lo`.
-/

namespace Tlog

theorem lsb_eq_testBit_zero (y : Nat) : lsb y = y.testBit 0 := by
  unfold lsb; rw [Nat.testBit_zero]
  by_cases h : y % 2 = 1 <;> simp [h]

theorem lsb_div_two_pow (x j : Nat) : lsb (x / 2 ^ j) = x.testBit j := by
  rw [lsb_eq_testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add]

theorem div_two_div_two_pow (x k : Nat) : x / 2 / 2 ^ k = x / 2 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.pow_succ]

theorem shiftUntilEq_eq : ∀ (T f s u : Nat), (∀ j, j < T → f / 2 ^ j ≠ s / 2 ^ j) →
    f / 2 ^ T = s / 2 ^ T → shiftUntilEq f s u = (f / 2 ^ T, s / 2 ^ T, u / 2 ^ T) := by
  intro T
  induction T with
  | zero =>
    intro f s u _ h
    simp only [Nat.pow_zero, Nat.div_one] at h ⊢
    rw [shiftUntilEq]; simp [h]
  | succ T ih =>
    intro f s u hne heq
    rw [shiftUntilEq]
    have h0 := hne 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    simp only [h0, ↓reduceIte]
    rw [ih (f / 2) (s / 2) (u / 2)]
    · simp only [div_two_div_two_pow]
    · intro j hj
      have := hne (j + 1) (by omega)
      simpa only [div_two_div_two_pow] using this
    · simpa only [div_two_div_two_pow] using heq

theorem shiftWhileLsbNe_eq : ∀ (T f s u : Nat),
    (∀ j, j < T → f / 2 ^ j ≠ s / 2 ^ j ∧ lsb (s / 2 ^ j) = true) →
    (f / 2 ^ T = s / 2 ^ T ∨ lsb (s / 2 ^ T) = false) →
    shiftWhileLsbNe f s u = (f / 2 ^ T, s / 2 ^ T, u / 2 ^ T) := by
  intro T
  induction T with
  | zero =>
    intro f s u _ h
    rw [shiftWhileLsbNe]
    simp only [Nat.pow_zero, Nat.div_one] at h
    have : (f = s ∨ (!lsb s) = true) := by
      rcases h with h | h
      · exact Or.inl h
      · right; simp [h]
    rw [ite_eq_left this]
    simp
  | succ T ih =>
    intro f s u hne hstop
    rw [shiftWhileLsbNe]
    obtain ⟨h0, h1⟩ := hne 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h0 h1
    have : ¬ (f = s ∨ (!lsb s) = true) := by simp [h0, h1]
    rw [ite_eq_right this]
    rw [ih (f / 2) (s / 2) (u / 2)]
    · simp only [div_two_div_two_pow]
    · intro j hj
      have := hne (j + 1) (by omega)
      simpa only [div_two_div_two_pow] using this
    · simpa only [div_two_div_two_pow] using hstop

/-- Every positive number has a lowest set bit. -/
theorem exists_lowbit : ∀ x : Nat, 0 < x → ∃ T, x % 2 ^ (T + 1) = 2 ^ T := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
  intro hx
  by_cases h : x % 2 = 1
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨T, hT⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨T + 1, ?_⟩
    have hx2 : x = 2 * (x / 2) := by omega
    rw [hx2, Nat.pow_succ 2 (T + 1), Nat.mul_comm (2 ^ (T + 1)) 2, Nat.mul_mod_mul_left, hT,
      two_pow_succ']

theorem testBit_aligned_add {lo z a j : Nat} (hlo : 2 ^ a ∣ lo) (hz : z < 2 ^ a) (hj : j < a) :
    (lo + z).testBit j = z.testBit j := by
  obtain ⟨c, rfl⟩ := hlo
  rw [Nat.testBit_two_pow_mul_add c hz, ite_eq_left hj]

theorem truncate_spec (lo hi n : Nat) (hlt : lo < hi) (hn : hi ≤ n)
    (hv : bitCeil (hi - lo) ∣ lo) :
    ∃ t, truncate lo hi n = (lo / 2 ^ t, (hi - 1) / 2 ^ t, (n - 1) / 2 ^ t) ∧
      ((IsPow2 (hi - lo) ∨ hi = n) → t = clog2 (hi - lo)) ∧
      (¬ (IsPow2 (hi - lo) ∨ hi = n) → (hi - lo) % 2 ^ (t + 1) = 2 ^ t) := by
  have hb := le_two_pow_clog2 (hi - lo)
  rw [bitCeil_eq_two_pow] at hv
  -- At level `clog2 (hi - lo)`, `lo` and `hi - 1` are in the same node.
  have hsame : lo / 2 ^ clog2 (hi - lo) = (hi - 1) / 2 ^ clog2 (hi - lo) :=
    (div_two_pow_eq_of_lt hv (by omega) (by omega)).symm
  -- Below it, they are not.
  have hdiff : ∀ j, j < clog2 (hi - lo) → lo / 2 ^ j ≠ (hi - 1) / 2 ^ j := by
    intro j hj
    have h2 : 2 ≤ hi - lo := by
      apply Classical.byContradiction; intro hc
      have : hi - lo = 1 := by omega
      rw [this] at hj; simp [clog2] at hj
    have := half_bitCeil_lt h2
    have : 2 ^ j ≤ 2 ^ (clog2 (hi - lo) - 1) := two_pow_le_two_pow_iff.2 (by omega)
    have : (lo + 2 ^ j) / 2 ^ j ≤ (hi - 1) / 2 ^ j := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (Nat.two_pow_pos j)] at this
    omega
  unfold truncate
  by_cases hhn : hi = n
  · refine ⟨clog2 (hi - lo), ?_, fun _ => rfl, fun h => absurd (Or.inr hhn) h⟩
    rw [ite_eq_left (by omega)]
    exact shiftUntilEq_eq _ _ _ _ hdiff hsame
  · rw [ite_eq_right (by omega)]
    by_cases hp : IsPow2 (hi - lo)
    · obtain ⟨a, ha⟩ := hp
      have hca : clog2 (hi - lo) = a := by rw [ha, clog2_two_pow]
      refine ⟨clog2 (hi - lo), ?_, fun _ => rfl, fun h => absurd (Or.inl ⟨a, ha⟩) h⟩
      apply shiftWhileLsbNe_eq _ _ _ _ _ (Or.inl hsame)
      intro j hj
      refine ⟨hdiff j hj, ?_⟩
      rw [lsb_div_two_pow, show hi - 1 = lo + (2 ^ a - 1) by have := Nat.two_pow_pos a; omega]
      rw [hca] at hj hv
      rw [testBit_aligned_add hv (by have := Nat.two_pow_pos a; omega) hj,
        Nat.testBit_two_pow_sub_one]
      simp [hj]
    · obtain ⟨T, hT⟩ := exists_lowbit (hi - lo) (by omega)
      have hTle : 2 ^ T ≤ hi - lo := by
        have := Nat.mod_le (hi - lo) (2 ^ (T + 1)); omega
      have hTa : T < clog2 (hi - lo) := by
        apply Classical.byContradiction; intro hc
        have : 2 ^ clog2 (hi - lo) ≤ 2 ^ T := two_pow_le_two_pow_iff.2 (by omega)
        exact hp ⟨T, by omega⟩
      have hm1 : (hi - lo - 1) % 2 ^ (T + 1) = 2 ^ T - 1 := by
        have hx := Nat.div_add_mod (hi - lo) (2 ^ (T + 1))
        rw [hT] at hx
        have hpos := Nat.two_pow_pos T
        have : hi - lo - 1 = 2 ^ (T + 1) * ((hi - lo) / 2 ^ (T + 1)) + (2 ^ T - 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [two_pow_succ']; omega)]
      have hbit : ∀ j, j ≤ T → (hi - 1).testBit j = decide (j < T) := by
        intro j hj
        rw [show hi - 1 = lo + (hi - lo - 1) by omega,
          testBit_aligned_add hv (by omega) (by omega)]
        have := Nat.testBit_mod_two_pow (hi - lo - 1) (T + 1) j
        rw [hm1, Nat.testBit_two_pow_sub_one] at this
        simp only [show j < T + 1 by omega, decide_true, Bool.true_and] at this
        exact this.symm
      refine ⟨T, ?_, fun h => by
        rcases h with h | h
        · exact absurd h hp
        · exact absurd h hhn, fun _ => hT⟩
      apply shiftWhileLsbNe_eq
      · intro j hj
        refine ⟨hdiff j (by omega), ?_⟩
        rw [lsb_div_two_pow, hbit j (by omega)]
        simp [hj]
      · right
        rw [lsb_div_two_pow, hbit T (Nat.le_refl T)]
        simp

end Tlog
