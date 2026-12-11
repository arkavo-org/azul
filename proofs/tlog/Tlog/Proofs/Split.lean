import Tlog.Proofs.Run

/-!
# Theorem 2: `split_interval` (PLANTS-09 §4.5.1)

With `last = end - 1` and `split` the highest bit where `start` and `last`
differ, write `start = P·2^(split+1) + r` with `r < 2^split`. Then
`mid = P·2^(split+1) + 2^split`, and `left_start` is `mid - 2^j` for the
`j` that step 2.4 computes.
-/

namespace Tlog

theorem xor_eq_zero_imp {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := Nat.testBit_xor a b i
  rw [h, Nat.zero_testBit] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- `y % 2^(s+1)` is `y % 2^s` plus bit `s`. -/
theorem mod_two_pow_succ_bit (y s : Nat) :
    y % 2 ^ (s + 1) = y % 2 ^ s + (if y.testBit s then 2 ^ s else 0) := by
  rw [Nat.mod_pow_succ]
  have hb : y.testBit s = decide (y / 2 ^ s % 2 = 1) := by
    rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add]
  rw [hb]
  have := Nat.mod_lt (y / 2 ^ s) (show 0 < 2 by decide)
  by_cases h : y / 2 ^ s % 2 = 1
  · simp [h]
  · have : y / 2 ^ s % 2 = 0 := by omega
    simp [this]

theorem split_facts (lo last : Nat) (hlt : lo < last) :
    ∃ P, lo = 2 ^ (msbIndex (lo ^^^ last) + 1) * P + lo % 2 ^ msbIndex (lo ^^^ last) ∧
      last = 2 ^ (msbIndex (lo ^^^ last) + 1) * P + 2 ^ msbIndex (lo ^^^ last) +
        last % 2 ^ msbIndex (lo ^^^ last) ∧
      clearLowBits last (msbIndex (lo ^^^ last)) =
        2 ^ (msbIndex (lo ^^^ last) + 1) * P + 2 ^ msbIndex (lo ^^^ last) := by
  have hx : lo ^^^ last ≠ 0 := fun h => by have := xor_eq_zero_imp h; omega
  generalize hs : msbIndex (lo ^^^ last) = s
  have hlt2 : lo ^^^ last < 2 ^ (s + 1) := by
    rw [← hs]; exact Nat.lt_log2_self
  have hbit : (lo ^^^ last).testBit s = true := by rw [← hs]; exact Nat.testBit_log2 hx
  have hP : lo / 2 ^ (s + 1) = last / 2 ^ (s + 1) := by
    apply xor_eq_zero_imp
    rw [← Nat.xor_div_two_pow]; exact Nat.div_eq_of_lt hlt2
  have hlo := Nat.div_add_mod lo (2 ^ (s + 1))
  have hla := Nat.div_add_mod last (2 ^ (s + 1))
  rw [hP] at hlo
  generalize last / 2 ^ (s + 1) = P at hlo hla
  have hml := mod_two_pow_succ_bit lo s
  have hma := mod_two_pow_succ_bit last s
  have hdiff : lo.testBit s ≠ last.testBit s := by
    rw [Nat.testBit_xor] at hbit
    cases h1 : lo.testBit s <;> cases h2 : last.testBit s <;> simp_all
  have hr1 := Nat.mod_lt lo (Nat.two_pow_pos s)
  have hr2 := Nat.mod_lt last (Nat.two_pow_pos s)
  have hpos := Nat.two_pow_pos s
  have hlob : lo.testBit s = false := by
    apply Classical.byContradiction; intro hc
    have h1 : lo.testBit s = true := by simpa using hc
    have h2 : last.testBit s = false := by rw [h1] at hdiff; simpa using hdiff.symm
    rw [h1] at hml; rw [h2] at hma
    simp only [↓reduceIte, Bool.false_eq_true] at hml hma
    omega
  have hlab : last.testBit s = true := by rw [hlob] at hdiff; simpa using hdiff.symm
  rw [hlob] at hml; rw [hlab] at hma
  simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hml hma
  refine ⟨P, by omega, by omega, ?_⟩
  unfold clearLowBits
  have hs2 : 2 ^ (s + 1) * P = 2 ^ s * (2 * P) := by
    rw [two_pow_succ', Nat.mul_assoc, Nat.mul_left_comm]
  have : last / 2 ^ s = 2 * P + 1 := by
    rw [show last = 2 ^ s * (2 * P + 1) + last % 2 ^ s by rw [Nat.mul_add, ← hs2]; omega,
      Nat.mul_add_div hpos, Nat.div_eq_of_lt hr2]
  rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm, hs2]

/-- Steps 2.4 and 2.5: `left_start + 2^j = mid`, aligned to `2^j`, with
`2^j ≤ 2 (mid - start)`. -/
theorem left_facts (lo s A : Nat) (hA : 2 ^ (s + 1) ∣ A) (hlo : lo = A + lo % 2 ^ s) :
    ∃ j, clearLowBits lo (match highestZeroBelow lo s with
        | some b => b + 1
        | none => 0) + 2 ^ j = A + 2 ^ s ∧
      2 ^ j ∣ clearLowBits lo (match highestZeroBelow lo s with
        | some b => b + 1
        | none => 0) ∧
      clearLowBits lo (match highestZeroBelow lo s with
        | some b => b + 1
        | none => 0) ≤ lo ∧
      2 ^ j ≤ 2 * (A + 2 ^ s - lo) := by
  obtain ⟨hsome, hnone⟩ := highestZeroBelow_spec lo s
  have hr := Nat.mod_lt lo (Nat.two_pow_pos s)
  have hpos := Nat.two_pow_pos s
  cases hz : highestZeroBelow lo s with
  | none =>
    have hall := hnone hz
    -- all `s` low bits of `lo` are set
    have hr1 : lo % 2 ^ s = 2 ^ s - 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < s
      · simp [hi, hall i hi]
      · simp [hi]
    refine ⟨0, ?_, Nat.one_dvd _, ?_, ?_⟩ <;> simp only [clearLowBits, Nat.pow_zero, Nat.div_one,
      Nat.mul_one] <;> omega
  | some b =>
    obtain ⟨hb, hlb, habove⟩ := hsome b hz
    simp only
    -- `r / 2^(b+1)` is all ones, and bit `b` of `r` is clear
    have hq : lo % 2 ^ s / 2 ^ (b + 1) = 2 ^ (s - (b + 1)) - 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases hi : i + (b + 1) < s
      · simp [hi, habove (i + (b + 1)) (by omega) hi, show i < s - (b + 1) by omega]
      · simp [hi, show ¬ i < s - (b + 1) by omega]
    have hrb : lo % 2 ^ s % 2 ^ (b + 1) = lo % 2 ^ s % 2 ^ b := by
      rw [mod_two_pow_succ_bit, Nat.testBit_mod_two_pow]
      simp [hb, hlb]
    have hmodb : lo % 2 ^ (b + 1) = lo % 2 ^ s % 2 ^ (b + 1) :=
      (Nat.mod_mod_of_dvd lo (two_pow_dvd_two_pow_iff.2 (by omega))).symm
    have hrb' := Nat.mod_lt (lo % 2 ^ s) (Nat.two_pow_pos b)
    have hsplit : 2 ^ (s - (b + 1)) * 2 ^ (b + 1) = 2 ^ s := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdm := Nat.div_add_mod (lo % 2 ^ s) (2 ^ (b + 1))
    rw [hq] at hdm
    have hcl : clearLowBits lo (b + 1) = lo - lo % 2 ^ (b + 1) := by
      unfold clearLowBits
      have := Nat.div_add_mod lo (2 ^ (b + 1)); rw [Nat.mul_comm] at this; omega
    have hbb : 2 ^ (b + 1) = 2 * 2 ^ b := two_pow_succ' b
    have hpb := Nat.two_pow_pos b
    have hmul : 2 ^ (b + 1) * (2 ^ (s - (b + 1)) - 1) = 2 ^ s - 2 ^ (b + 1) := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm, hsplit]
    rw [hmul, hrb] at hdm
    have hle : 2 ^ (b + 1) ≤ 2 ^ s := two_pow_le_two_pow_iff.2 (by omega)
    rw [hbb] at hle hdm
    refine ⟨b + 1, ?_, ?_, ?_, ?_⟩
    · rw [hcl, hmodb, hrb, hbb]
      generalize lo % 2 ^ s % 2 ^ b = r at hdm hrb' ⊢
      generalize lo % 2 ^ s = R at hdm hlo
      omega
    · unfold clearLowBits; exact Nat.dvd_mul_left _ _
    · unfold clearLowBits; exact Nat.div_mul_le_self _ _
    · rw [hbb]
      generalize lo % 2 ^ s % 2 ^ b = r at hdm hrb'
      generalize lo % 2 ^ s = R at hdm hlo
      omega

theorem selectSubtrees_spec' (lo hi : Nat) (h : lo ≤ hi) (left right : Subtree)
    (hs : selectSubtrees lo hi = (left, right)) :
    Valid left.lo left.hi ∧ Valid right.lo right.hi ∧
    left.lo ≤ lo ∧ lo ≤ left.hi ∧ left.hi = right.lo ∧ right.lo ≤ hi ∧ hi = right.hi ∧
    left.hi - left.lo ≤ bitCeil (hi - lo) ∧ right.hi - right.lo ≤ bitCeil (hi - lo) ∧
    (2 ≤ hi - lo → left.lo < left.hi ∧ right.lo < right.hi) := by
  have hbc := le_bitCeil (hi - lo)
  unfold selectSubtrees at hs
  split at hs
  · simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have h1 : bitCeil (hi - lo) = 1 := by
      rw [bitCeil_eq_two_pow]
      have : clog2 (hi - lo) = 0 := by simp [clog2]; omega
      rw [this]
    have h0 : bitCeil (hi - hi) = 1 := by rw [Nat.sub_self]; decide
    simp only
    refine ⟨⟨h, by rw [h1]; exact Nat.one_dvd _⟩, ⟨Nat.le_refl _, by rw [h0]; exact Nat.one_dvd _⟩,
      Nat.le_refl _, h, by trivial, Nat.le_refl _, by trivial, by omega, by omega, fun h2 => by omega⟩
  rename_i hsz
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  simp only
  obtain ⟨P, hlo, hlast, hmid⟩ := split_facts lo (hi - 1) (by omega)
  rw [hmid]
  generalize msbIndex (lo ^^^ (hi - 1)) = s at hlo hlast ⊢
  have hA : 2 ^ (s + 1) ∣ 2 ^ (s + 1) * P := Nat.dvd_mul_right _ _
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := left_facts lo s (2 ^ (s + 1) * P) hA hlo
  generalize clearLowBits lo _ = ls at hj1 hj2 hj3 ⊢
  generalize 2 ^ (s + 1) * P = A at hA hlo hlast hj1 hj4 ⊢
  have hpos := Nat.two_pow_pos s
  have hpj := Nat.two_pow_pos j
  have hr2 := Nat.mod_lt (hi - 1) hpos
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, hj3, by omega, by trivial, by omega, by trivial, ?_, by omega,
    fun _ => ⟨by omega, by omega⟩⟩
  · rw [show A + 2 ^ s - ls = 2 ^ j by omega, bitCeil_two_pow]; exact hj2
  · refine Nat.dvd_trans (bitCeil_dvd_two_pow (j := s) (by omega)) ?_
    exact Nat.dvd_add (Nat.dvd_trans (two_pow_dvd_two_pow_iff.2 (Nat.le_succ s)) hA)
      (Nat.dvd_refl _)
  · rw [show A + 2 ^ s - ls = 2 ^ j by omega]
    rw [bitCeil_eq_two_pow] at hbc ⊢
    apply two_pow_le_two_pow_iff.2
    apply Classical.byContradiction; intro hc
    have : 2 ^ (clog2 (hi - lo) + 1) ≤ 2 ^ j := two_pow_le_two_pow_iff.2 (by omega)
    rw [two_pow_succ'] at this
    omega

end Tlog
