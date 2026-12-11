import Tlog.Subtree

/-!
# `BIT_CEIL` and the RFC 9162 split point

Facts about `bitCeil` and `largestPow2Lt` that the proofs share.
-/

namespace Tlog

/-- The exponent of `bitCeil n`. -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

theorem bitCeil_eq_two_pow (n : Nat) : bitCeil n = 2 ^ clog2 n := by
  unfold bitCeil clog2; split <;> rfl

theorem le_bitCeil (n : Nat) : n ≤ bitCeil n := (bitCeil_spec n).2.1

theorem bitCeil_pos (n : Nat) : 0 < bitCeil n := by
  rw [bitCeil_eq_two_pow]; exact Nat.two_pow_pos _

theorem bitCeil_le_two_pow {n j : Nat} (h : n ≤ 2 ^ j) : bitCeil n ≤ 2 ^ j :=
  (bitCeil_spec n).2.2 _ ⟨j, rfl⟩ h

theorem bitCeil_dvd_two_pow {n j : Nat} (h : n ≤ 2 ^ j) : bitCeil n ∣ 2 ^ j := by
  have := bitCeil_le_two_pow h
  rw [bitCeil_eq_two_pow] at this ⊢
  exact two_pow_dvd_of_le this

theorem bitCeil_two_pow (j : Nat) : bitCeil (2 ^ j) = 2 ^ j :=
  Nat.le_antisymm (bitCeil_le_two_pow (Nat.le_refl _)) (le_bitCeil _)

/-- `bitCeil n` is the unique power of two `p` with `p / 2 < n ≤ p` (for `n ≥ 1`). -/
theorem bitCeil_eq_of {n j : Nat} (h1 : n ≤ 2 ^ j) (h2 : j = 0 ∨ 2 ^ (j - 1) < n) :
    bitCeil n = 2 ^ j := by
  apply Nat.le_antisymm (bitCeil_le_two_pow h1)
  rw [bitCeil_eq_two_pow]
  apply two_pow_le_two_pow_iff.2
  rcases h2 with h2 | h2
  · omega
  · have := le_bitCeil n
    rw [bitCeil_eq_two_pow] at this
    have := two_pow_lt_two_pow_iff.1 (Nat.lt_of_lt_of_le h2 this)
    omega

theorem two_pow_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b :=
  Nat.le_antisymm (two_pow_le_two_pow_iff.1 (Nat.le_of_eq h))
    (two_pow_le_two_pow_iff.1 (Nat.le_of_eq h.symm))

theorem clog2_two_pow (j : Nat) : clog2 (2 ^ j) = j := by
  have := bitCeil_two_pow j
  rw [bitCeil_eq_two_pow] at this
  exact two_pow_inj this

/-- `2 ^ (clog2 n - 1) < n` for `n ≥ 2`: the half of `BIT_CEIL(n)` is below `n`. -/
theorem half_bitCeil_lt {n : Nat} (h : 2 ≤ n) : 2 ^ (clog2 n - 1) < n := by
  have hn : ¬ n ≤ 1 := by omega
  unfold clog2
  simp only [hn, ↓reduceIte, Nat.add_sub_cancel]
  have := Nat.log2_self_le (n := n - 1) (by omega)
  omega

theorem clog2_pos {n : Nat} (h : 2 ≤ n) : 0 < clog2 n := by
  have hn : ¬ n ≤ 1 := by omega
  unfold clog2; simp only [hn, ↓reduceIte]; omega

/-- The split point: for `n ≥ 2`, `k = 2 ^ (clog2 n - 1)`, `k < n ≤ 2k`. -/
theorem largestPow2Lt_eq {n : Nat} (h : 2 ≤ n) : largestPow2Lt n = 2 ^ (clog2 n - 1) := by
  have hn : ¬ n ≤ 1 := by omega
  unfold largestPow2Lt clog2; simp only [hn, ↓reduceIte, Nat.add_sub_cancel]

theorem bitCeil_eq_two_mul_largestPow2Lt {n : Nat} (h : 2 ≤ n) :
    bitCeil n = 2 * largestPow2Lt n := by
  rw [bitCeil_eq_two_pow, largestPow2Lt_eq h, ← two_pow_succ', Nat.sub_add_cancel (clog2_pos h)]

theorem largestPow2Lt_bounds {n : Nat} (h : 2 ≤ n) :
    largestPow2Lt n < n ∧ n ≤ 2 * largestPow2Lt n := by
  have := le_bitCeil n
  rw [bitCeil_eq_two_mul_largestPow2Lt h] at this
  exact ⟨largestPow2Lt_lt (by omega), this⟩

/-- The split point of `n` is the split point of every `m` with `k < m ≤ 2k`. -/
theorem largestPow2Lt_eq_of {m j : Nat} (h1 : 2 ^ j < m) (h2 : m ≤ 2 * 2 ^ j) :
    largestPow2Lt m = 2 ^ j := by
  have hm : 2 ≤ m := by have := Nat.two_pow_pos j; omega
  have hb : bitCeil m = 2 ^ (j + 1) := by
    apply bitCeil_eq_of (by rw [two_pow_succ']; exact h2)
    right; simpa using h1
  have := bitCeil_eq_two_mul_largestPow2Lt hm
  rw [hb, two_pow_succ'] at this
  omega

theorem isPow2_largestPow2Lt (n : Nat) : IsPow2 (largestPow2Lt n) := ⟨_, rfl⟩

/-- `x &&& (BIT_CEIL(s) - 1) = 0` is divisibility by `BIT_CEIL(s)`. -/
theorem and_bitCeil_sub_one_eq_zero_iff (x s : Nat) :
    x &&& (bitCeil s - 1) = 0 ↔ bitCeil s ∣ x := by
  rw [bitCeil_eq_two_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.dvd_iff_mod_eq_zero]

/-- A valid subtree with `lo < k < hi`, where `k` is a multiple of
`bitCeil (hi - lo)`... starts at zero. Used for the third case of
`SUBTREE_SUBPROOF` and in theorem 8. -/
theorem straddle_lo_eq_zero {lo hi j : Nat} (hv : bitCeil (hi - lo) ∣ lo)
    (h1 : lo < 2 ^ j) (h2 : 2 ^ j < hi) : lo = 0 := by
  rw [bitCeil_eq_two_pow] at hv
  obtain ⟨c, hc⟩ := hv
  have hb := le_bitCeil (hi - lo)
  rw [bitCeil_eq_two_pow] at hb
  rcases Nat.lt_or_ge (clog2 (hi - lo)) j with hlt | hge
  · -- 2^a ∣ 2^j and lo < 2^j: then lo + 2^a ≤ 2^j < hi ≤ lo + 2^a
    have hd : 2 ^ clog2 (hi - lo) ∣ 2 ^ j := two_pow_dvd_of_le
      (two_pow_le_two_pow_iff.2 (Nat.le_of_lt hlt))
    obtain ⟨d, hd⟩ := hd
    have hp := Nat.two_pow_pos (clog2 (hi - lo))
    have : c < d := by
      rw [hc, hd] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have : 2 ^ clog2 (hi - lo) * (c + 1) ≤ 2 ^ clog2 (hi - lo) * d :=
      Nat.mul_le_mul_left _ this
    rw [Nat.mul_add, Nat.mul_one, ← hc, ← hd] at this
    omega
  · have : 2 ^ j ≤ 2 ^ clog2 (hi - lo) := two_pow_le_two_pow_iff.2 hge
    rcases c with _ | c
    · simpa using hc
    · have : 2 ^ clog2 (hi - lo) ≤ 2 ^ clog2 (hi - lo) * (c + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega

end Tlog
