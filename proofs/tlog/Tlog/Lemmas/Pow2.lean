/-!
# Powers of two over `Nat`

Arithmetic helpers used by the proofs. Nothing here mentions the model.
-/

namespace Tlog

theorem two_pow_le_two_pow_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b :=
  Nat.pow_le_pow_iff_right (by decide)

theorem two_pow_lt_two_pow_iff {a b : Nat} : 2 ^ a < 2 ^ b ↔ a < b :=
  Nat.pow_lt_pow_iff_right (by decide)

theorem two_pow_dvd_two_pow_iff {a b : Nat} : 2 ^ a ∣ 2 ^ b ↔ a ≤ b :=
  Nat.pow_dvd_pow_iff_le_right (by decide)

theorem two_pow_succ' (a : Nat) : 2 ^ (a + 1) = 2 * 2 ^ a := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-- Powers of two are totally ordered by divisibility. -/
theorem two_pow_dvd_of_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : 2 ^ a ∣ 2 ^ b :=
  two_pow_dvd_two_pow_iff.2 (two_pow_le_two_pow_iff.1 h)

/-- If `2^j ∣ x` and `x < y < x + 2^j`... the block of `x` at level `j`. -/
theorem div_two_pow_eq_of_lt {x y j : Nat} (hx : 2 ^ j ∣ x) (h1 : x ≤ y) (h2 : y < x + 2 ^ j) :
    y / 2 ^ j = x / 2 ^ j := by
  obtain ⟨c, rfl⟩ := hx
  have hp := Nat.two_pow_pos j
  rw [Nat.mul_div_cancel_left _ hp]
  have : y = 2 ^ j * c + (y - 2 ^ j * c) := by omega
  rw [this, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega)]
  omega

theorem mul_two_pow_div {c j : Nat} : 2 ^ j * c / 2 ^ j = c :=
  Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)

theorem div_two_pow_succ (x j : Nat) : x / 2 ^ (j + 1) = x / 2 ^ j / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem div_two_pow_add (x a b : Nat) : x / 2 ^ (a + b) = x / 2 ^ a / 2 ^ b := by
  rw [Nat.pow_add, Nat.div_div_eq_div_mul]

end Tlog
