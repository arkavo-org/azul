import Tlog.Subtree

/-!
# Theorem 9 (optional): the `u64` bridge

`BitVec 64` transliterations of the Rust `Subtree::new` and
`Subtree::split_interval` (`crates/tlog_core/src/lib.rs`, rev `6e38b1c`),
including the `size > 2^63` branch, `next_power_of_two`, `ilog2`, and the
shifts. Unlike the rest of the model, these follow `lib.rs`, not the spec:
their job is to connect the Rust to the `Nat` spec.

Rust semantics used, from `core::num` in rustc 1.100.1 (the toolchain this
was checked against):

* `u64::next_power_of_two(x)` is `checked_next_power_of_two(x)`, which is
  `let m1 = x.saturating_sub(1); if m1 as i64 >= 0 { Some(1 << m1.bit_width()) }
  else { None }`, with `bit_width(m) = 64 - m.leading_zeros()`. `None`
  panics in debug builds and wraps to `0` in release builds; it is modeled
  as `0`. `Subtree::new` calls it only when `x ≤ 2^63`, where it is `Some`.
* `u64::ilog2(x)` for `x ≠ 0` is `NonZero::ilog2`, i.e.
  `64 - 1 - x.leading_zeros()`.
* `1 << s` for `s < 64` is `BitVec.shiftLeft 1 s`. Every shift amount in
  `split_interval` is at most 63, so no shift overflows.
-/

namespace Tlog

/-- `u64::next_power_of_two` (core's `checked_next_power_of_two`; overflow
modeled as the release-build result `0`). -/
def rustNextPowerOfTwo (x : BitVec 64) : BitVec 64 :=
  let m1 := if x = 0#64 then 0#64 else x - 1#64        -- saturating_sub(1)
  if m1.msb = false then 1#64 <<< (64 - m1.clz.toNat)   -- m1 as i64 >= 0
  else 0#64

/-- `u64::ilog2` for a nonzero argument, as a `Nat` shift amount. -/
def rustIlog2 (x : BitVec 64) : Nat := 63 - x.clz.toNat

/-- `Subtree::new(lo, hi).is_ok()`. -/
def rustSubtreeNew (lo hi : BitVec 64) : Bool :=
  if lo > hi then false
  else
    let size := hi - lo
    if size > (1#64 <<< 63) then lo == 0#64
    else
      let s := rustNextPowerOfTwo size
      (lo &&& (s - 1#64)) == 0#64

/-- `Subtree::split_interval(lo, hi)`, with subtrees as `(lo, hi)` pairs. -/
def rustSplitInterval (lo hi : BitVec 64) :
    Option ((BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64)) :=
  if lo > hi then none
  else if hi - lo ≤ 1#64 then some ((lo, hi), (hi, hi))
  else
    let last := hi - 1#64
    let split := rustIlog2 (lo ^^^ last)
    let mask := (1#64 <<< split) - 1#64
    let mid := last &&& ~~~mask
    let leftSplit := if (~~~lo &&& mask) == 0#64 then 0 else rustIlog2 (~~~lo &&& mask) + 1
    let left := lo &&& ~~~((1#64 <<< leftSplit) - 1#64)
    some ((left, mid), (mid, hi))

/-- Read a pair of `u64` subtrees back as `Nat` subtrees. -/
def subtreePairToNat (p : (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64)) :
    Subtree × Subtree :=
  (⟨p.1.1.toNat, p.1.2.toNat⟩, ⟨p.2.1.toNat, p.2.2.toNat⟩)

end Tlog
