import Tlog.Classic
import Tlog.Structure
import Tlog.U64

/-!
# Headline theorems

Statements only at checkpoint 1; every proof is `sorry`.

Conventions:
* `H : HashInput α → α` is `HASH` with RFC 9162 domain separation, and
  `e : α` is `HASH()`. Every theorem holds for all `α`, `H`, `e`.
* Soundness theorems take `Function.Injective H` as a hypothesis. That is
  injectivity on leaf and node inputs only; nothing is assumed about `e`.
* `[lo, hi)` is the spec's `[start, end)`; `slice D lo hi` is `D[lo:hi]`.
-/

namespace Tlog

variable {α : Type}

/-! ## Theorem 1: subtree validity (PLANTS-09 §4.1)

The model of `Subtree::new` accepts exactly the valid subtrees, and returns
the interval unchanged. -/

theorem subtreeNew_spec (lo hi : Nat) :
    subtreeNew lo hi = if Valid lo hi then some ⟨lo, hi⟩ else none := by
  sorry

/-! ## Theorem 2: `split_interval` (PLANTS-09 §4.5.1)

The guarantees -09 §4.5.1 lists, plus non-emptiness. `left` may start before
`lo`: it covers the interval, it does not partition it. -/

theorem selectSubtrees_spec (lo hi : Nat) (h : lo ≤ hi) (left right : Subtree)
    (hs : selectSubtrees lo hi = (left, right)) :
    -- left and right are valid subtrees
    Valid left.lo left.hi ∧ Valid right.lo right.hi ∧
    -- left.start ≤ start ≤ left.end = right.start ≤ end = right.end
    left.lo ≤ lo ∧ lo ≤ left.hi ∧ left.hi = right.lo ∧ right.lo ≤ hi ∧ hi = right.hi ∧
    -- each subtree's size is at most BIT_CEIL(end - start)
    left.hi - left.lo ≤ bitCeil (hi - lo) ∧ right.hi - right.lo ≤ bitCeil (hi - lo) ∧
    -- if end - start ≥ 2, both are non-empty
    (2 ≤ hi - lo → left.lo < left.hi ∧ right.lo < right.hi) := by
  sorry

/-! ## Theorem 3: inclusion completeness (PLANTS-09 §4.3, §4.3.2)

The spec's proof for entry `i` of `[lo, hi)` is `PATH(i - lo, D[lo:hi])`
(§4.3). It evaluates to `MTH(D[lo:hi])` from `MTH({d[i]})`. -/

theorem inclusion_complete (H : HashInput α → α) (e : α) (D : List ByteArray)
    (lo hi i : Nat) (hv : Valid lo hi) (hn : hi ≤ D.length) (hlo : lo ≤ i) (hhi : i < hi) :
    evaluateInclusion H (path H e (i - lo) (slice D lo hi)) lo hi i
        (H (.leaf (D[i]'(by omega)))) =
      some (mth H e (slice D lo hi)) := by
  sorry

/-! ## Theorem 4: inclusion soundness (PLANTS-09 §4.3.2) -/

/-- If a proof evaluates to `r = MTH(D')` for a subtree of size `|D'|`, then
the entry hash is the leaf hash of `D'[i - lo]`. -/
theorem inclusion_sound (H : HashInput α → α) (e : α) (hinj : Function.Injective H)
    (p : List α) (lo hi i : Nat) (h r : α) (D' : List ByteArray)
    (heval : evaluateInclusion H p lo hi i h = some r)
    (hr : r = mth H e D') (hlen : D'.length = hi - lo) :
    ∃ hlt : i - lo < D'.length, h = H (.leaf D'[i - lo]) := by
  sorry

/-- Any proof that evaluates has exactly the length of the spec's path.
Needs neither injectivity nor any relation to `MTH`. -/
theorem inclusion_length (H : HashInput α → α) (e : α) (p : List α) (lo hi i : Nat)
    (h r : α) (heval : evaluateInclusion H p lo hi i h = some r)
    (D' : List ByteArray) (hlen : D'.length = hi - lo) :
    p.length = (path H e (i - lo) D').length := by
  sorry

/-- Evaluation succeeds only on step 1's preconditions. -/
theorem evaluateInclusion_pre (H : HashInput α → α) (p : List α) (lo hi i : Nat)
    (h r : α) (heval : evaluateInclusion H p lo hi i h = some r) :
    Valid lo hi ∧ lo ≤ i ∧ i < hi := by
  sorry

/-! ## Theorem 5: consistency completeness (PLANTS-09 §4.4.1, §4.4.3) -/

theorem consistency_complete [DecidableEq α] (H : HashInput α → α) (e : α)
    (D : List ByteArray) (lo hi : Nat) (hv : Valid lo hi) (hn : hi ≤ D.length) :
    verifyConsistency H e (subtreeProof H e lo hi D) D.length (mth H e D) lo hi
        (mth H e (slice D lo hi)) = true := by
  sorry

/-! ## Theorem 6: consistency soundness (PLANTS-09 §4.4.3) -/

theorem consistency_sound [DecidableEq α] (H : HashInput α → α) (e : α)
    (hinj : Function.Injective H) (p : List α) (n : Nat) (root : α) (lo hi : Nat)
    (h : α) (D : List ByteArray)
    (hacc : verifyConsistency H e p n root lo hi h = true)
    (hD : D.length = n) (hroot : root = mth H e D) :
    h = mth H e (slice D lo hi) := by
  sorry

/-- Any accepted consistency proof has exactly the length of the spec's
proof. (Not in the brief: the analogue of `inclusion_length`.) -/
theorem consistency_length [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α)
    (hacc : verifyConsistency H e p n root lo hi h = true)
    (D : List ByteArray) (hD : D.length = n) :
    p.length = (subtreeProof H e lo hi D).length := by
  sorry

/-- Verification succeeds only on step 1's preconditions. -/
theorem verifyConsistency_pre [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α)
    (hacc : verifyConsistency H e p n root lo hi h = true) :
    Valid lo hi ∧ hi ≤ n := by
  sorry

/-! ## Theorem 7: classic wrappers (RFC 9162 §2.1.3, §2.1.4)

Completeness and soundness of `verify_inclusion_proof` and
`verify_consistency_proof`, including `m = 0` (empty proof, `m_hash =
HASH()`) and `m = n`. Then agreement with the literal RFC 9162 procedures on
the RFC's domain, and the two generator identities -09 §4.4.1 claims. -/

theorem verifyInclusionProof_complete [DecidableEq α] (H : HashInput α → α) (e : α)
    (D : List ByteArray) (i : Nat) (hi : i < D.length) :
    verifyInclusionProof H (path H e i D) D.length (mth H e D) i (H (.leaf D[i])) = true := by
  sorry

theorem verifyInclusionProof_sound [DecidableEq α] (H : HashInput α → α) (e : α)
    (hinj : Function.Injective H) (p : List α) (n : Nat) (root : α) (i : Nat) (h : α)
    (D : List ByteArray) (hacc : verifyInclusionProof H p n root i h = true)
    (hD : D.length = n) (hroot : root = mth H e D) :
    ∃ hlt : i < D.length, h = H (.leaf D[i]) := by
  sorry

theorem verifyConsistencyProof_complete [DecidableEq α] (H : HashInput α → α) (e : α)
    (D : List ByteArray) (m : Nat) (hm : m ≤ D.length) :
    verifyConsistencyProof H e (subtreeProof H e 0 m D) D.length (mth H e D) m
        (mth H e (D.take m)) = true := by
  sorry

theorem verifyConsistencyProof_sound [DecidableEq α] (H : HashInput α → α) (e : α)
    (hinj : Function.Injective H) (p : List α) (n : Nat) (root : α) (m : Nat) (mh : α)
    (D : List ByteArray) (hacc : verifyConsistencyProof H e p n root m mh = true)
    (hD : D.length = n) (hroot : root = mth H e D) :
    m ≤ n ∧ mh = mth H e (D.take m) := by
  sorry

/-- RFC 9162 §2.1.3.2 is the -09 wrapper, on every input. -/
theorem rfcVerifyInclusion_eq [DecidableEq α] (H : HashInput α → α) (p : List α)
    (n : Nat) (root : α) (i : Nat) (h : α) :
    rfcVerifyInclusion H i n h p root = verifyInclusionProof H p n root i h := by
  sorry

/-- RFC 9162 §2.1.4.2 is the -09 wrapper on its domain `0 < first < second`. -/
theorem rfcVerifyConsistency_eq [DecidableEq α] (H : HashInput α → α) (e : α)
    (p : List α) (m n : Nat) (mh root : α) (h0 : 0 < m) (hmn : m < n) :
    rfcVerifyConsistency H m n mh root p = verifyConsistencyProof H e p n root m mh := by
  sorry

/-- -09 §4.4.1: `SUBTREE_PROOF(0, end, D_n) = PROOF(end, D_n)`. -/
theorem rfcProof_eq (H : HashInput α → α) (e : α) (m : Nat) (D : List ByteArray)
    (h0 : 0 < m) (hm : m ≤ D.length) :
    rfcProof H e m D = subtreeProof H e 0 m D := by
  sorry

/-- -09 §4.4.1: `SUBTREE_PROOF(start, start + 1, D_n) = PATH(start, D_n)`. -/
theorem path_eq_subtreeProof (H : HashInput α → α) (e : α) (i : Nat) (D : List ByteArray)
    (hi : i < D.length) :
    subtreeProof H e i (i + 1) D = path H e i D := by
  sorry

/-! ## Theorem 8: subtrees are tree nodes (PLANTS-09 Appendix B.2)

A full subtree's root is always a node, and a partial subtree's root is a
node iff `end = n`. Otherwise (the fringe case) `[lo, hi)` is a
right-truncation of the node `[lo, min(lo + BIT_CEIL(hi - lo), n))`. -/

theorem isNode_valid (n lo hi : Nat) (h : IsNode n lo hi) :
    Valid lo hi ∧ lo < hi ∧ hi ≤ n := by
  sorry

theorem isNode_iff (n lo hi : Nat) (hv : Valid lo hi) (hlt : lo < hi) (hn : hi ≤ n) :
    IsNode n lo hi ↔ (IsPow2 (hi - lo) ∨ hi = n) := by
  sorry

theorem isNode_fringe (n lo hi : Nat) (hv : Valid lo hi) (hlt : lo < hi) (hn : hi ≤ n) :
    IsNode n lo (min (lo + bitCeil (hi - lo)) n) := by
  sorry

/-! ## Theorem 9 (optional): the `u64` bridge

On every 64-bit input, the `BitVec 64` transliterations of the Rust agree
with the `Nat` model. -/

theorem rustSubtreeNew_eq (lo hi : BitVec 64) :
    rustSubtreeNew lo hi = (subtreeNew lo.toNat hi.toNat).isSome := by
  sorry

theorem rustSplitInterval_eq (lo hi : BitVec 64) :
    (rustSplitInterval lo hi).map subtreePairToNat = splitInterval lo.toNat hi.toNat := by
  sorry

/-! ## Theorem 10 (stretch): collision extraction

Theorems 4 and 6 without injectivity. These are `def`s, not theorems: the
result type carries the collision, so a proof must compute an explicit pair
`x ≠ y` with `H x = H y` from any accepted proof whose conclusion fails.
(A `Prop`-level "conclusion ∨ ∃ collision" would be classically equivalent to
theorems 4 and 6, and would add nothing.) Theorems 4 and 6 become
corollaries. -/

def inclusionCollision [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (lo hi i : Nat) (h r : α) (D' : List ByteArray)
    (heval : evaluateInclusion H p lo hi i h = some r)
    (hr : r = mth H e D') (hlen : D'.length = hi - lo)
    (hbad : ¬ ∃ hlt : i - lo < D'.length, h = H (.leaf D'[i - lo])) :
    { xy : HashInput α × HashInput α // xy.1 ≠ xy.2 ∧ H xy.1 = H xy.2 } :=
  sorry

def consistencyCollision [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α) (D : List ByteArray)
    (hacc : verifyConsistency H e p n root lo hi h = true)
    (hD : D.length = n) (hroot : root = mth H e D)
    (hbad : h ≠ mth H e (slice D lo hi)) :
    { xy : HashInput α × HashInput α // xy.1 ≠ xy.2 ∧ H xy.1 = H xy.2 } :=
  sorry

end Tlog
