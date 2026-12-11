import Tlog.U64
import Tlog.Proofs.Split

/-!
# Theorem 9: the `u64` bridge

The word-level facts come from core's `BitVec.clz` lemmas, so no
`bv_decide` (and no native-code axiom) is needed.
-/

namespace Tlog

/-! ### Word-level facts -/

/-- `clz` locates the most significant set bit. -/
theorem clz_facts (x : BitVec 64) (h : x ≠ 0#64) :
    x.clz.toNat ≤ 63 ∧ 2 ^ (63 - x.clz.toNat) ≤ x.toNat ∧ x.toNat < 2 ^ (64 - x.clz.toNat) := by
  have hle := BitVec.clz_le (x := x)
  have hne : x.clz ≠ ((64 : Nat) : BitVec 64) := fun hc => h (BitVec.clz_eq_iff_eq_zero.1 hc)
  have h64 : (((64 : Nat) : BitVec 64)).toNat = 64 := rfl
  rw [BitVec.le_def, h64] at hle
  have hne' : x.clz.toNat ≠ 64 := fun hc => hne (BitVec.toNat_eq.2 (by rw [hc, h64]))
  exact ⟨by omega, BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) h,
    BitVec.toNat_lt_two_pow_sub_clz⟩

theorem clz_zero : (0#64 : BitVec 64).clz = 64#64 :=
  BitVec.clz_eq_iff_eq_zero.2 rfl

/-! ### From words to `Nat` -/

theorem log2_eq_of_div {x k : Nat} (h : x / 2 ^ k = 1) : Nat.log2 x = k := by
  have hpos := Nat.two_pow_pos k
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have h1 : 2 ^ k ≤ x := by
    apply Classical.byContradiction; intro hc
    rw [Nat.div_eq_of_lt (by omega)] at h; cases h
  have h2 : x < 2 ^ (k + 1) := by
    rw [two_pow_succ']
    apply Classical.byContradiction; intro hc
    have : 2 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le hpos).2 (by omega)
    omega
  have := (Nat.le_log2 hx).2 h1
  have := (Nat.log2_lt hx).2 h2
  omega

theorem log2_eq_of_testBit {y b : Nat} (hb : y.testBit b = true)
    (habove : ∀ c, b < c → y.testBit c = false) : Nat.log2 y = b := by
  have hy : y ≠ 0 := by rintro rfl; simp at hb
  obtain ⟨h1, h2⟩ := msbIndex_spec y hy
  unfold msbIndex at h1 h2
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [h2 b h] at hb; cases hb
  · rw [habove _ h] at h1; cases h1

theorem rustIlog2_eq (x : BitVec 64) (h : x ≠ 0#64) :
    rustIlog2 x = Nat.log2 x.toNat ∧ rustIlog2 x ≤ 63 ∧ x.clz.toNat ≤ 63 := by
  obtain ⟨h63, h1, h2⟩ := clz_facts x h
  have hx : x.toNat ≠ 0 := fun hc => h (BitVec.toNat_eq.2 hc)
  have := (Nat.le_log2 hx).2 h1
  have := (Nat.log2_lt hx).2 h2
  unfold rustIlog2
  exact ⟨by omega, by omega, h63⟩

theorem toNat_one_shiftLeft {j : Nat} (hj : j < 64) : (1#64 <<< j).toNat = 2 ^ j := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have : 2 ^ j < 2 ^ 64 := two_pow_lt_two_pow_iff.2 hj
  show 1 * 2 ^ j % 2 ^ 64 = 2 ^ j
  rw [Nat.one_mul, Nat.mod_eq_of_lt this]

theorem rustNextPowerOfTwo_eq (x : BitVec 64) (hx : x.toNat ≤ 2 ^ 63) :
    (rustNextPowerOfTwo x).toNat = bitCeil x.toNat := by
  unfold rustNextPowerOfTwo
  by_cases hs : x.toNat ≤ 1
  · have hm : (if x = 0#64 then 0#64 else x - 1#64) = 0#64 := by
      by_cases h0 : x = 0#64
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0, BitVec.toNat_eq, BitVec.toNat_sub_of_le]
        · show x.toNat - 1 = 0; omega
        · rw [BitVec.le_def]; show 1 ≤ x.toNat
          have : x.toNat ≠ 0 := fun h => h0 (BitVec.toNat_eq.2 h)
          omega
    simp only [hm, clz_zero]
    unfold bitCeil
    rw [ite_eq_left hs]
    rfl
  have h0 : x ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; change x.toNat = 0 at this; omega
  have hle : 1#64 ≤ x := by rw [BitVec.le_def]; show 1 ≤ x.toNat; omega
  have hm1 : (x - 1#64).toNat = x.toNat - 1 := BitVec.toNat_sub_of_le hle
  have hm0 : x - 1#64 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hm1] at this; change x.toNat - 1 = 0 at this; omega
  have hmsb : (x - 1#64).msb = false := by
    rw [BitVec.msb_eq_decide, hm1]; simp only [decide_eq_false_iff_not]; omega
  obtain ⟨hl, hl63, hclz⟩ := rustIlog2_eq (x - 1#64) hm0
  rw [hm1] at hl
  unfold rustIlog2 at hl hl63
  have hlog : Nat.log2 (x.toNat - 1) < 63 :=
    (Nat.log2_lt (by omega)).2 (by omega)
  rw [ite_eq_right h0]
  simp only [hmsb, ↓reduceIte]
  rw [toNat_one_shiftLeft (by omega)]
  unfold bitCeil
  rw [ite_eq_right hs]
  congr 1
  omega

theorem toNat_lowMask {j : Nat} (hj : j < 64) : ((1#64 <<< j) - 1#64).toNat = 2 ^ j - 1 := by
  rw [BitVec.toNat_sub_of_le, toNat_one_shiftLeft hj]
  · rfl
  · rw [BitVec.le_def, toNat_one_shiftLeft hj]; exact Nat.two_pow_pos j

theorem toNat_not_testBit (m : BitVec 64) (i : Nat) :
    (~~~m).toNat.testBit i = (decide (i < 64) && !m.toNat.testBit i) := by
  rw [BitVec.testBit_toNat, BitVec.getLsbD_not, BitVec.testBit_toNat]

theorem toNat_clearMask (x : BitVec 64) {j : Nat} (hj : j < 64) :
    (x &&& ~~~((1#64 <<< j) - 1#64)).toNat = clearLowBits x.toNat j := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, Nat.testBit_and, toNat_not_testBit, toNat_lowMask hj,
    Nat.testBit_two_pow_sub_one, clearLowBits_spec]
  by_cases hi : i < 64
  · by_cases hji : j ≤ i
    · simp [hi, hji, show ¬ i < j by omega]
    · simp [hji, show i < j by omega]
  · have : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (two_pow_le_two_pow_iff.2 (by omega)))
    simp [hi, this]

theorem leftSplit_eq (lo : BitVec 64) {split : Nat} (hs : split ≤ 63) :
    (if (~~~lo &&& ((1#64 <<< split) - 1#64)) == 0#64 then 0
      else rustIlog2 (~~~lo &&& ((1#64 <<< split) - 1#64)) + 1) =
    (match highestZeroBelow lo.toNat split with
      | some b => b + 1
      | none => 0) := by
  generalize hy : ~~~lo &&& ((1#64 <<< split) - 1#64) = y
  have hbit : ∀ i, y.toNat.testBit i = (decide (i < split) && !lo.toNat.testBit i) := by
    intro i
    rw [← hy, BitVec.toNat_and, Nat.testBit_and, toNat_lowMask (by omega),
      Nat.testBit_two_pow_sub_one, BitVec.testBit_toNat, BitVec.getLsbD_not,
      ← BitVec.testBit_toNat]
    by_cases hi : i < split
    · simp [hi, show i < 64 by omega]
    · simp [hi]
  obtain ⟨hsome, hnone⟩ := highestZeroBelow_spec lo.toNat split
  cases hz : highestZeroBelow lo.toNat split with
  | none =>
    have hall := hnone hz
    have : y = 0#64 := by
      rw [BitVec.toNat_eq]
      apply Nat.eq_of_testBit_eq; intro i
      rw [hbit]
      show _ = Nat.testBit 0 i
      rw [Nat.zero_testBit]
      by_cases hi : i < split
      · simp [hi, hall i hi]
      · simp [hi]
    simp [this]
  | some b =>
    obtain ⟨hb, hlb, habove⟩ := hsome b hz
    have hyb : y.toNat.testBit b = true := by rw [hbit]; simp [hb, hlb]
    have hy0 : y ≠ 0#64 := by
      rintro rfl; simp at hyb
    have hlog : Nat.log2 y.toNat = b := by
      apply log2_eq_of_testBit hyb
      intro c hc
      rw [hbit]
      by_cases hcs : c < split
      · simp [hcs, habove c hc hcs]
      · simp [hcs]
    have hne : (y == 0#64) = false := by simpa using hy0
    rw [hne, (rustIlog2_eq y hy0).1, hlog]
    rfl

/-! ### The two bridges -/

theorem rustSubtreeNew_eq' (lo hi : BitVec 64) :
    rustSubtreeNew lo hi = (subtreeNew lo.toNat hi.toNat).isSome := by
  unfold rustSubtreeNew subtreeNew
  have hlo := lo.isLt
  have hhi := hi.isLt
  by_cases hgt : lo > hi
  · have : ¬ lo.toNat ≤ hi.toNat := by
      rw [GT.gt, BitVec.lt_def] at hgt; omega
    simp [hgt, this]
  have hle : lo.toNat ≤ hi.toNat := by rw [GT.gt, BitVec.lt_def] at hgt; omega
  have hsz : (hi - lo).toNat = hi.toNat - lo.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.2 hle)
  have h63 : (1#64 <<< 63 : BitVec 64).toNat = 2 ^ 63 := rfl
  simp only [hgt, ↓reduceIte, hle, true_and]
  by_cases hbig : hi - lo > 1#64 <<< 63
  · rw [GT.gt, BitVec.lt_def, h63, hsz] at hbig
    have hbc : bitCeil (hi.toNat - lo.toNat) = 2 ^ 64 :=
      bitCeil_eq_of (by omega) (Or.inr (by simpa using hbig))
    have hbig' : hi - lo > 1#64 <<< 63 := by rw [GT.gt, BitVec.lt_def, h63, hsz]; exact hbig
    simp only [hbig', ↓reduceIte]
    rw [hbc, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlo]
    rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.toNat_eq]
    simp
  · simp only [hbig, ↓reduceIte]
    rw [GT.gt, BitVec.lt_def, h63, hsz] at hbig
    have hnp := rustNextPowerOfTwo_eq (hi - lo) (by rw [hsz]; omega)
    rw [hsz] at hnp
    have hone : 1#64 ≤ rustNextPowerOfTwo (hi - lo) := by
      rw [BitVec.le_def, hnp]; exact bitCeil_pos _
    rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_and,
      BitVec.toNat_sub_of_le hone, hnp]
    simp

theorem rustSplitInterval_eq' (lo hi : BitVec 64) :
    (rustSplitInterval lo hi).map subtreePairToNat = splitInterval lo.toNat hi.toNat := by
  unfold rustSplitInterval splitInterval
  by_cases hgt : lo > hi
  · have : ¬ lo.toNat ≤ hi.toNat := by rw [GT.gt, BitVec.lt_def] at hgt; omega
    simp only [hgt, ↓reduceIte, this, Option.map_none]
  have hle : lo.toNat ≤ hi.toNat := by rw [GT.gt, BitVec.lt_def] at hgt; omega
  have hsz : (hi - lo).toNat = hi.toNat - lo.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.2 hle)
  simp only [hgt, ↓reduceIte, hle]
  unfold selectSubtrees
  by_cases h1 : hi - lo ≤ 1#64
  · have h1' : hi.toNat - lo.toNat ≤ 1 := by rw [BitVec.le_def, hsz] at h1; exact h1
    simp only [h1, ↓reduceIte, h1', Option.map_some, subtreePairToNat]
  have h1' : ¬ hi.toNat - lo.toNat ≤ 1 := by rw [BitVec.le_def, hsz] at h1; exact h1
  simp only [h1, ↓reduceIte, h1', Option.map_some, subtreePairToNat]
  have hle1 : 1#64 ≤ hi := by rw [BitVec.le_def]; show 1 ≤ hi.toNat; omega
  have hlast : (hi - 1#64).toNat = hi.toNat - 1 := BitVec.toNat_sub_of_le hle1
  have hxor : (lo ^^^ (hi - 1#64)).toNat = lo.toNat ^^^ (hi.toNat - 1) := by
    rw [BitVec.toNat_xor, hlast]
  have hx0 : lo ^^^ (hi - 1#64) ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [hxor] at this
    have := xor_eq_zero_imp this
    omega
  obtain ⟨hsp, hsp63, _⟩ := rustIlog2_eq _ hx0
  rw [hxor] at hsp
  rw [leftSplit_eq lo hsp63, hsp]
  have hsp63' : msbIndex (lo.toNat ^^^ (hi.toNat - 1)) ≤ 63 := by
    unfold msbIndex; omega
  have hls : (match highestZeroBelow lo.toNat (msbIndex (lo.toNat ^^^ (hi.toNat - 1))) with
      | some b => b + 1
      | none => 0) < 64 := by
    obtain ⟨hsome, _⟩ := highestZeroBelow_spec lo.toNat (msbIndex (lo.toNat ^^^ (hi.toNat - 1)))
    cases hz : highestZeroBelow lo.toNat (msbIndex (lo.toNat ^^^ (hi.toNat - 1))) with
    | none => decide
    | some b => have := (hsome b hz).1; show b + 1 < 64; omega
  unfold msbIndex at hsp63' hls
  rw [toNat_clearMask _ hls, toNat_clearMask _ (by omega), hlast]
  rfl

end Tlog
