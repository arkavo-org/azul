import Tlog.MTH
import Tlog.Subtree

/-!
# Tree structure: which intervals are nodes of `MTH(D_n)`

`IsNode n lo hi` says that `[lo, hi)` is a node of the Merkle Tree over `n`
leaves. The definition follows RFC 9162 §2.1.1: the root is `[0, n)`, and a
node of size greater than 1 has children split at the largest power of two
smaller than its size. These are exactly the slices that `mth` recurses on,
so node `[lo, hi)` has hash `MTH(D[lo:hi])` by construction.
-/

namespace Tlog

/-- `[lo, hi)` is a node of the Merkle Tree over `n` leaves. -/
inductive IsNode (n : Nat) : Nat → Nat → Prop where
  | root : 0 < n → IsNode n 0 n
  | left {lo hi : Nat} : IsNode n lo hi → 1 < hi - lo →
      IsNode n lo (lo + largestPow2Lt (hi - lo))
  | right {lo hi : Nat} : IsNode n lo hi → 1 < hi - lo →
      IsNode n (lo + largestPow2Lt (hi - lo)) hi

end Tlog
