import Tlog.Proofs.Sound
import Tlog.Inclusion

/-!
# One level of the §4.4.3 loop

Arithmetic lemmas: the shift helpers, and one iteration of step 8 at the
boundary between a child node and its parent.
-/

namespace Tlog

variable {α : Type}

theorem lsb_iff (x : Nat) : lsb x = true ↔ x % 2 = 1 := by
  simp [lsb]

theorem lsb_eq_false_iff (x : Nat) : lsb x = false ↔ x % 2 = 0 := by
  simp only [lsb, beq_eq_false_iff_ne, ne_eq]; omega

/-- Shifting `a * 2^d` (with `a` odd) until its LSB is set takes `d` steps. -/
theorem shiftUntilLsbSn_odd (a : Nat) (ha : a % 2 = 1) :
    ∀ (d f t : Nat), shiftUntilLsbSn f (a * 2 ^ d) t = (f / 2 ^ d, a, t / 2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro f t
    rw [shiftUntilLsbSn]
    have : lsb a = true := (lsb_iff a).2 ha
    simp [this]
  | succ d ih =>
    intro f t
    rw [shiftUntilLsbSn]
    have hpos := Nat.two_pow_pos d
    have hne : a * 2 ^ (d + 1) ≠ 0 := by
      rw [Nat.pow_succ]; exact Nat.mul_ne_zero (by omega) (by omega)
    have hl : lsb (a * 2 ^ (d + 1)) = false := by
      rw [lsb_eq_false_iff, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
    simp only [hne, hl, Bool.false_eq_true, or_self, ↓reduceIte]
    have : a * 2 ^ (d + 1) / 2 = a * 2 ^ d := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    rw [this, ih, div_two_pow_succ, div_two_pow_succ, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2]

/-- With `fn = sn`, `shiftUntilLsbSn` is `shiftUntilLsb`. -/
theorem shiftUntilLsbSn_diag : ∀ (x t : Nat),
    shiftUntilLsbSn x x t = ((shiftUntilLsb x t).1, (shiftUntilLsb x t).1, (shiftUntilLsb x t).2) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
  intro t
  rw [shiftUntilLsbSn, shiftUntilLsb]
  split
  · simp
  · rename_i h
    rw [ih (x / 2) (by simp at h; omega)]

/-- Step 8 at a left child: the proof element is the right sibling (8.3). -/
theorem consLoop_stepL (H : HashInput α → α) (x : α) (rest : List α) (f s t : Nat) (fr sr : α)
    (hs : s % 2 = 0) (hst : s < t) :
    consLoop H (x :: rest) f s t fr sr = consLoop H rest (f / 2) (s / 2) (t / 2) fr (H (.node sr x)) := by
  have ht : t ≠ 0 := by omega
  have hl : lsb s = false := (lsb_eq_false_iff s).2 hs
  have hne : s ≠ t := by omega
  simp [consLoop, ht, hl, hne]

/-- Step 8 at a right child: the proof element is the left sibling (8.2). -/
theorem consLoop_stepR (H : HashInput α → α) (x : α) (rest : List α) (f a d t : Nat) (fr sr : α)
    (ha : a % 2 = 1) (hd : d = 0 ∨ a * 2 ^ d = t) (hst : a * 2 ^ d ≤ t) :
    consLoop H (x :: rest) f (a * 2 ^ d) t fr sr =
      consLoop H rest (f / 2 ^ (d + 1)) (a / 2) (t / 2 ^ (d + 1))
        (if f < a * 2 ^ d then H (.node x fr) else fr) (H (.node x sr)) := by
  have hpos := Nat.two_pow_pos d
  have hs0 : a * 2 ^ d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have ht : t ≠ 0 := by omega
  have hc : lsb (a * 2 ^ d) = true ∨ a * 2 ^ d = t := by
    rcases hd with rfl | hd
    · left; simpa [lsb_iff] using ha
    · right; exact hd
  have hc' : (lsb (a * 2 ^ d) = true ∨ a * 2 ^ d = t) = True := eq_true hc
  simp only [consLoop, ht, ↓reduceIte, hc']
  rw [shiftUntilLsbSn_odd a ha d f t]
  simp only [div_two_pow_succ]

/-! ## Levels

`lo / 2^j`, `(hi - 1) / 2^j` and `g / 2^j` are the loop variables `fn`, `sn`
and `tn` at level `j`. -/

theorem div_lt_div_of_dvd {x y j : Nat} (hy : 2 ^ j ∣ y) (h : x < y) : x / 2 ^ j < y / 2 ^ j := by
  obtain ⟨c, rfl⟩ := hy
  rw [mul_two_pow_div, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), Nat.mul_comm]
  exact h

theorem div_lt_div_iff_of_dvd {x y j : Nat} (hy : 2 ^ j ∣ y) : x / 2 ^ j < y / 2 ^ j ↔ x < y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    have := Nat.div_le_div_right (c := 2 ^ j) (Nat.le_of_not_lt h')
    omega
  · exact div_lt_div_of_dvd hy

theorem dvd_two_pow_of_le {j k y : Nat} (h : j ≤ k) (hy : 2 ^ k ∣ y) : 2 ^ j ∣ y :=
  Nat.dvd_trans (two_pow_dvd_two_pow_iff.2 h) hy

/-- Step 8 for the right sibling of a left child of size `2^j`. -/
theorem consLoop_left_level (H : HashInput α → α) (x : α) (rest : List α) (lo hi g y j : Nat)
    (fr sr : α) (hy : 2 ^ (j + 1) ∣ y) (h1 : y ≤ hi - 1) (h2 : hi - 1 < y + 2 ^ j)
    (hg : y + 2 ^ j ≤ g) :
    consLoop H (x :: rest) (lo / 2 ^ j) ((hi - 1) / 2 ^ j) (g / 2 ^ j) fr sr =
      consLoop H rest (lo / 2 ^ (j + 1)) ((hi - 1) / 2 ^ (j + 1)) (g / 2 ^ (j + 1)) fr
        (H (.node sr x)) := by
  have hyj : 2 ^ j ∣ y := dvd_two_pow_of_le (Nat.le_succ j) hy
  have hs : (hi - 1) / 2 ^ j = y / 2 ^ j := div_two_pow_eq_of_lt hyj h1 h2
  obtain ⟨c, rfl⟩ := hy
  have hyd : 2 ^ (j + 1) * c / 2 ^ j = 2 * c := by
    rw [two_pow_succ', Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc, mul_two_pow_div]
    omega
  have hg' : 2 * c < g / 2 ^ j := by
    have := Nat.div_le_div_right (c := 2 ^ j) hg
    rw [Nat.add_div_right _ (Nat.two_pow_pos j), hyd] at this
    omega
  rw [consLoop_stepL H x rest _ _ _ fr sr (by rw [hs, hyd]; omega) (by rw [hs, hyd]; exact hg')]
  simp only [div_two_pow_succ]

/-- Step 8 for the left sibling of a right child of size at most `2^jr`, whose
parent has size greater than `2^j`. -/
theorem consLoop_right_level (H : HashInput α → α) (x : α) (rest : List α) (lo hi g y j jr : Nat)
    (fr sr : α) (hy : 2 ^ (j + 1) ∣ y) (hjr : jr ≤ j) (h1 : y + 2 ^ j ≤ hi - 1)
    (h2 : hi - 1 < y + 2 ^ j + 2 ^ jr) (hg : hi - 1 ≤ g)
    (hedge : jr = j ∨ g < y + 2 ^ j + 2 ^ jr) :
    consLoop H (x :: rest) (lo / 2 ^ jr) ((hi - 1) / 2 ^ jr) (g / 2 ^ jr) fr sr =
      consLoop H rest (lo / 2 ^ (j + 1)) ((hi - 1) / 2 ^ (j + 1)) (g / 2 ^ (j + 1))
        (if lo < y + 2 ^ j then H (.node x fr) else fr) (H (.node x sr)) := by
  have hpj := Nat.two_pow_pos j
  have hpjr := Nat.two_pow_pos jr
  have hjrj : 2 ^ jr ≤ 2 ^ j := two_pow_le_two_pow_iff.2 hjr
  obtain ⟨c, rfl⟩ := hy
  have hsplit : 2 ^ j = 2 ^ (j - jr) * 2 ^ jr := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hjr]
  -- the right child starts at (2c + 1) * 2^j
  have hstart : 2 ^ (j + 1) * c + 2 ^ j = 2 ^ jr * ((2 * c + 1) * 2 ^ (j - jr)) := by
    rw [two_pow_succ', hsplit]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (2 ^ jr) (2 * c * 2 ^ (j - jr)), Nat.mul_comm (2 ^ jr) (2 ^ (j - jr))]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hdvd : 2 ^ jr ∣ 2 ^ (j + 1) * c + 2 ^ j := ⟨_, hstart⟩
  have hs : (hi - 1) / 2 ^ jr = (2 * c + 1) * 2 ^ (j - jr) := by
    rw [div_two_pow_eq_of_lt hdvd h1 (by omega), hstart, mul_two_pow_div]
  have hge : (2 * c + 1) * 2 ^ (j - jr) ≤ g / 2 ^ jr := by
    rw [← hs]; exact Nat.div_le_div_right hg
  have hd : j - jr = 0 ∨ (2 * c + 1) * 2 ^ (j - jr) = g / 2 ^ jr := by
    rcases hedge with h | h
    · left; omega
    · right
      rw [← hs, div_two_pow_eq_of_lt hdvd h1 (by omega), div_two_pow_eq_of_lt hdvd (by omega) h]
  rw [hs, consLoop_stepR H x rest _ _ _ _ fr sr (by omega) hd hge]
  have hlev : jr + (j - jr + 1) = j + 1 := by omega
  have hq : (2 * c + 1) / 2 = c := by omega
  have hhi : (hi - 1) / 2 ^ (j + 1) = c := by
    have := div_two_pow_eq_of_lt (x := 2 ^ (j + 1) * c) (y := hi - 1) (j := j + 1) ⟨c, rfl⟩
      (by omega) (by have := two_pow_succ' j; omega)
    rw [this, mul_two_pow_div]
  have hcond : (lo / 2 ^ jr < (2 * c + 1) * 2 ^ (j - jr)) ↔ lo < 2 ^ (j + 1) * c + 2 ^ j := by
    rw [← mul_two_pow_div (c := (2 * c + 1) * 2 ^ (j - jr)) (j := jr), ← hstart]
    exact div_lt_div_iff_of_dvd hdvd
  rw [hq, hhi, ← div_two_pow_add, ← div_two_pow_add, hlev]
  simp only [hcond]

end Tlog
