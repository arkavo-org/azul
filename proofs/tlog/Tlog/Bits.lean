/-!
# Integer notation (PLANTS-09 §2, RFC 9162 §2.1.1)

All arithmetic is over `Nat`. Fixed-width (`u64`) behaviour is covered by
`Tlog.U64` and by the differential test, not here.

Each definition below is computable, so the oracle can run it. Each comes
with a characterization theorem that restates the spec's English definition,
so that the computable form is not trusted on its own.
-/

namespace Tlog

/-- `p` is a power of two. -/
def IsPow2 (p : Nat) : Prop := ∃ j, p = 2 ^ j

theorem isPow2_iff (n : Nat) : IsPow2 n ↔ (n ≠ 0 ∧ 2 ^ n.log2 = n) := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Nat.ne_of_gt (Nat.two_pow_pos j), by rw [Nat.log2_two_pow]⟩
  · rintro ⟨_, h⟩
    exact ⟨n.log2, h.symm⟩

instance : DecidablePred IsPow2 := fun n =>
  decidable_of_iff _ (isPow2_iff n).symm

/-- `LSB(n)` (PLANTS-09 §2): "the least-significant bit of n's binary
representation. Equivalently, it is the remainder when n is divided by 2."
`lsb n = true` means "LSB(n) is set". -/
def lsb (n : Nat) : Bool := n % 2 == 1

/-- `BIT_CEIL(n)` (PLANTS-09 §2): "the smallest power of 2 that is greater or
equal to n". See `bitCeil_spec`. -/
def bitCeil (n : Nat) : Nat :=
  if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

/-- RFC 9162 §2.1.1: for `n > 1`, "let k be the largest power of two smaller
than n (i.e., k < n <= 2k)". See `largestPow2Lt_spec`. The value for `n ≤ 1`
is irrelevant; the spec never uses it. -/
def largestPow2Lt (n : Nat) : Nat := 2 ^ Nat.log2 (n - 1)

theorem largestPow2Lt_pos (n : Nat) : 0 < largestPow2Lt n := Nat.two_pow_pos _

theorem largestPow2Lt_lt {n : Nat} (h : 1 < n) : largestPow2Lt n < n := by
  unfold largestPow2Lt
  have := Nat.log2_self_le (n := n - 1) (by omega)
  omega

/-! ## Characterizations (spec English ↔ computable definition) -/

/-- `bitCeil n` is the smallest power of two that is `≥ n`. -/
theorem bitCeil_spec (n : Nat) :
    IsPow2 (bitCeil n) ∧ n ≤ bitCeil n ∧
      ∀ p, IsPow2 p → n ≤ p → bitCeil n ≤ p := by
  sorry

/-- `largestPow2Lt n` is the power of two `k` with `k < n ≤ 2k` (unique). -/
theorem largestPow2Lt_spec (n : Nat) (h : 1 < n) :
    IsPow2 (largestPow2Lt n) ∧ largestPow2Lt n < n ∧ n ≤ 2 * largestPow2Lt n := by
  sorry

/-! ## Helpers for §4.5.1 -/

/-- "the bit index of the most significant bit" of a nonzero `x`. Bits are
numbered from the least significant bit, starting at zero. See
`msbIndex_spec`. -/
def msbIndex (x : Nat) : Nat := Nat.log2 x

/-- `x` "with the least significant `j` bits set to zero". -/
def clearLowBits (x j : Nat) : Nat := x / 2 ^ j * 2 ^ j

/-- "Within the least significant `j` bits of `x`, ... the bit index of the
most significant bit with value zero, if any." Searches bit `j - 1` down to
bit `0`. -/
def highestZeroBelow (x j : Nat) : Option Nat :=
  (List.range j).reverse.find? fun b => !x.testBit b

theorem msbIndex_spec (x : Nat) (hx : x ≠ 0) :
    x.testBit (msbIndex x) = true ∧ ∀ j, msbIndex x < j → x.testBit j = false := by
  sorry

theorem clearLowBits_spec (x j i : Nat) :
    (clearLowBits x j).testBit i = (decide (j ≤ i) && x.testBit i) := by
  sorry

theorem highestZeroBelow_spec (x j : Nat) :
    (∀ b, highestZeroBelow x j = some b →
        b < j ∧ x.testBit b = false ∧ ∀ c, b < c → c < j → x.testBit c = true) ∧
    (highestZeroBelow x j = none → ∀ c, c < j → x.testBit c = true) := by
  sorry

end Tlog
