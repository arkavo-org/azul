import Tlog.Bits

/-!
# The Merkle Tree Hash (RFC 9162 §2.1.1)

The ground truth. Defined from the RFC text, not from `lib.rs`.

The hash is abstract. `HashInput α` is the byte string that RFC 9162 feeds to
`HASH`, with its domain separation made explicit:

* `leaf d`     is `0x00 || d`        (`MTH({d}) = HASH(0x00 || d)`)
* `node l r`   is `0x01 || l || r`   (`HASH(0x01 || MTH(..) || MTH(..))`)

`H : HashInput α → α` is `HASH` composed with that encoding. The third input
the RFC uses, the empty string (`MTH({}) = HASH()`), is not a constructor:
it is the separate parameter `e : α`. No theorem needs `HASH()` to differ
from the other hashes, so the soundness theorems assume injectivity of `H`
only on leaf and node inputs, which is a weaker assumption.

Every theorem is stated for every `α`, `H` and `e`, so one proof covers
SHA-256 and SHA-384.
-/

namespace Tlog

/-- An input to `HASH`, with RFC 9162's `0x00`/`0x01` domain separation. -/
inductive HashInput (α : Type) where
  /-- `0x00 || d` -/
  | leaf (d : ByteArray)
  /-- `0x01 || l || r` -/
  | node (l r : α)
  deriving DecidableEq

/-- `D[k1:k2]` (RFC 9162 §2.1.1): `{d[k1], d[k1+1], ..., d[k2-1]}`, of length
`k2 - k1` when `k1 ≤ k2 ≤ |D|`. -/
def slice {β : Type} (D : List β) (k1 k2 : Nat) : List β :=
  (D.drop k1).take (k2 - k1)

variable {α : Type}

/-- `MTH(D_n)`, RFC 9162 §2.1.1:

* `MTH({}) = HASH()`
* `MTH({d[0]}) = HASH(0x00 || d[0])`
* for `n > 1`, with `k` the largest power of two smaller than `n`,
  `MTH(D_n) = HASH(0x01 || MTH(D[0:k]) || MTH(D[k:n]))`. -/
def mth (H : HashInput α → α) (e : α) (D : List ByteArray) : α :=
  if h0 : D.length = 0 then e
  else if h1 : D.length = 1 then H (.leaf (D[0]'(by omega)))
  else
    let k := largestPow2Lt D.length
    H (.node (mth H e (D.take k)) (mth H e (D.drop k)))
termination_by D.length
decreasing_by
  all_goals
    have := largestPow2Lt_lt (n := D.length) (by omega)
    have := largestPow2Lt_pos D.length
    simp only [List.length_take, List.length_drop]
    omega

/-! ## Injectivity is satisfiable

For a real hash such as SHA-256, `Function.Injective H` is false: the domain
is infinite and the codomain is 32 bytes. The soundness theorems are
therefore vacuous when instantiated at SHA-256/384. Their meaning is
symbolic: in the free term algebra below, where `H` is injective, no
accepted proof proves a false statement. The stretch theorems in
`Tlog.Collision` give the non-vacuous form, which extracts an explicit
collision from any accepted bad proof.

`freeH` shows that the injectivity hypothesis is consistent, so the
soundness theorems are not vacuously true. It is also the hash that the
brute-force checks use. -/

/-- Hash terms of the free algebra: the hash of an input is the input itself. -/
inductive FreeHash where
  | empty
  | leaf (d : ByteArray)
  | node (l r : FreeHash)
  deriving DecidableEq

/-- The injective "hash" into the free algebra. -/
def freeH : HashInput FreeHash → FreeHash
  | .leaf d => .leaf d
  | .node l r => .node l r

theorem freeH_injective : Function.Injective freeH := by
  intro x y h
  cases x <;> cases y <;> simp_all [freeH]

end Tlog
