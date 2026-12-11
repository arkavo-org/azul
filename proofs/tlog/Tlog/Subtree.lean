import Tlog.Bits

/-!
# Subtrees (PLANTS-09 §4.1) and covering subtrees (PLANTS-09 §4.5.1)

Naming: the spec's `start`/`end` are `lo`/`hi` here (`end` is a Lean
keyword); this also matches `lib.rs`.
-/

namespace Tlog

/-- A subtree, as the half-open interval `[lo, hi)`. Carries no invariant:
validity is the separate predicate `Valid`, because `Subtree::split_interval`
builds `Subtree` values without going through `Subtree::new`. -/
structure Subtree where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- PLANTS-09 §4.1, minus the bound `end ≤ n` (which needs a tree):
`start ≤ end`, and `start` is a multiple of `BIT_CEIL(end - start)`. -/
def Valid (lo hi : Nat) : Prop := lo ≤ hi ∧ bitCeil (hi - lo) ∣ lo

instance (lo hi : Nat) : Decidable (Valid lo hi) := by
  unfold Valid; infer_instance

/-- PLANTS-09 §4.1 in full: `[lo, hi)` is a valid subtree of a tree of size
`n`, i.e. `0 ≤ start ≤ end ≤ n` and the alignment condition. -/
def ValidIn (n lo hi : Nat) : Prop := Valid lo hi ∧ hi ≤ n

instance (n lo hi : Nat) : Decidable (ValidIn n lo hi) := by
  unfold ValidIn; infer_instance

/-- Model of `Subtree::new`: the -09 §4.1 C++ `is_valid_subtree` check in
its mask form, `start & (BIT_CEIL(size) - 1) == 0`, over `Nat`.

The C++ (and the Rust) also have a `size > 2^63` branch. It exists only
because `bit_ceil` overflows 64 bits; over `Nat` it is unnecessary, and it
would be wrong for `lo ≥ 2^64`. Theorem 9 (`Tlog.U64`) relates the 64-bit
version, branch included, to this one. -/
def subtreeNew (lo hi : Nat) : Option Subtree :=
  if lo ≤ hi ∧ lo &&& (bitCeil (hi - lo) - 1) = 0 then some ⟨lo, hi⟩ else none

/-- PLANTS-09 §4.5.1 "Selecting Two Subtrees", transliterated from the
numbered prose (not the Python). Precondition `lo ≤ hi` (theorem 2's
hypothesis); `splitInterval` below adds the check.

1. If end - start is less than or equal to 1, return the subtrees
   [start, end) and [end, end).
2. Otherwise:
   1. Let last be end - 1, the last index in [start, end).
   2. Let split be the bit index of the most significant bit where start
      and last differ.
   3. Let mid be last with the least significant split bits set to zero.
   4. Within the least significant split bits of start, let b be the bit
      index of the most significant bit with value zero, if any:
      1. If there is such a bit, let left_split be b + 1.
      2. Otherwise, let left_split be zero.
   5. Let left_start be start with the least significant left_split bits
      set to zero.
   6. Return the subtrees [left_start, mid) and [mid, end). -/
def selectSubtrees (lo hi : Nat) : Subtree × Subtree :=
  if hi - lo ≤ 1 then
    (⟨lo, hi⟩, ⟨hi, hi⟩)                                    -- 1
  else
    let last := hi - 1                                      -- 2.1
    let split := msbIndex (lo ^^^ last)                     -- 2.2
    let mid := clearLowBits last split                      -- 2.3
    let leftSplit :=                                        -- 2.4
      match highestZeroBelow lo split with
      | some b => b + 1                                     -- 2.4.1
      | none => 0                                           -- 2.4.2
    let leftStart := clearLowBits lo leftSplit              -- 2.5
    (⟨leftStart, mid⟩, ⟨mid, hi⟩)                           -- 2.6

/-- Model of `Subtree::split_interval`: rejects `lo > hi` (the spec's
`[start, end)` notation presupposes `start ≤ end`, §2). -/
def splitInterval (lo hi : Nat) : Option (Subtree × Subtree) :=
  if lo ≤ hi then some (selectSubtrees lo hi) else none

end Tlog
