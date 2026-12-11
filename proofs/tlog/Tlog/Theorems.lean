import Tlog.Classic
import Tlog.Structure
import Tlog.U64
import Tlog.Proofs.Main
import Tlog.Proofs.Rfc
import Tlog.Proofs.Nodes
import Tlog.Proofs.Split
import Tlog.Proofs.U64

/-!
# Headline theorems

Each proof here is one line or a short assembly; the work is in
`Tlog/Proofs/` and `Tlog/Lemmas/`. `Axioms.lean` checks that every theorem
uses only `propext`, `Classical.choice` and `Quot.sound`.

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
  unfold subtreeNew Valid
  simp only [and_bitCeil_sub_one_eq_zero_iff]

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
  exact selectSubtrees_spec' lo hi h left right hs

/-! ## Theorem 3: inclusion completeness (PLANTS-09 §4.3, §4.3.2)

The spec's proof for entry `i` of `[lo, hi)` is `PATH(i - lo, D[lo:hi])`
(§4.3). It evaluates to `MTH(D[lo:hi])` from `MTH({d[i]})`. -/

theorem inclusion_complete (H : HashInput α → α) (e : α) (D : List ByteArray)
    (lo hi i : Nat) (hv : Valid lo hi) (hn : hi ≤ D.length) (hlo : lo ≤ i) (hhi : i < hi) :
    evaluateInclusion H (path H e (i - lo) (slice D lo hi)) lo hi i
        (H (.leaf (D[i]'(by omega)))) =
      some (mth H e (slice D lo hi)) := by
  have hlen : (slice D lo hi).length = hi - lo := length_slice D lo hi hn
  have hm : i - lo < (slice D lo hi).length := by omega
  rw [evaluateInclusion_eq H _ lo hi i _ hv hlo hhi,
    ← path_eq_subtreeSubproof H e (hi - lo) (slice D lo hi) (i - lo) hlen (by omega),
    ite_eq_left (consLen_honest H e (hi - lo) (slice D lo hi) (i - lo) (i - lo + 1) true hlen),
    consEval_honest H e (hi - lo) (slice D lo hi) (i - lo) (i - lo + 1) true _ hlen
      (genDom_leaf (by omega))
      (fun _ => by rw [← leaf_eq_mth_slice H e _ _ hm, getElem_slice D lo hi i hn hlo hhi])]
  rfl

/-! ## Theorem 4: inclusion soundness (PLANTS-09 §4.3.2) -/

/-- If a proof evaluates to `r = MTH(D')` for a subtree of size `|D'|`, then
the entry hash is the leaf hash of `D'[i - lo]`. -/
theorem inclusion_sound (H : HashInput α → α) (e : α) (hinj : Function.Injective H)
    (p : List α) (lo hi i : Nat) (h r : α) (D' : List ByteArray)
    (heval : evaluateInclusion H p lo hi i h = some r)
    (hr : r = mth H e D') (hlen : D'.length = hi - lo) :
    ∃ hlt : i - lo < D'.length, h = H (.leaf D'[i - lo]) := by
  classical
  apply Classical.byContradiction
  intro hbad
  obtain ⟨xy, _, hne, heq⟩ := inclusion_find H e p lo hi i h r D' heval hr hlen hbad
  exact hne (hinj heq)

/-- Any proof that evaluates has exactly the length of the spec's path.
Needs neither injectivity nor any relation to `MTH`. -/
theorem inclusion_length (H : HashInput α → α) (e : α) (p : List α) (lo hi i : Nat)
    (h r : α) (heval : evaluateInclusion H p lo hi i h = some r)
    (D' : List ByteArray) (hlen : D'.length = hi - lo) :
    p.length = (path H e (i - lo) D').length := by
  obtain ⟨hv, hlo, hhi, _, hl⟩ := inclusion_consEval H p lo hi i h r heval
  rw [hl, ← path_eq_subtreeSubproof H e (hi - lo) D' (i - lo) hlen (by omega),
    consLen_honest H e (hi - lo) D' (i - lo) (i - lo + 1) true hlen]

/-- Evaluation succeeds only on step 1's preconditions. -/
theorem evaluateInclusion_pre (H : HashInput α → α) (p : List α) (lo hi i : Nat)
    (h r : α) (heval : evaluateInclusion H p lo hi i h = some r) :
    Valid lo hi ∧ lo ≤ i ∧ i < hi := by
  exact evaluateInclusion_pre' H p lo hi i h r heval

/-! ## Theorem 5: consistency completeness (PLANTS-09 §4.4.1, §4.4.3) -/

theorem consistency_complete [DecidableEq α] (H : HashInput α → α) (e : α)
    (D : List ByteArray) (lo hi : Nat) (hv : Valid lo hi) (hn : hi ≤ D.length) :
    verifyConsistency H e (subtreeProof H e lo hi D) D.length (mth H e D) lo hi
        (mth H e (slice D lo hi)) = true := by
  by_cases heq : lo = hi
  · subst heq
    simp [subtreeProof, verifyConsistency, hv, hn, slice, mth_nil]
  have hlt : lo < hi := Nat.lt_of_le_of_ne hv.1 heq
  rw [show subtreeProof H e lo hi D = subtreeSubproof H e lo hi D true by simp [subtreeProof, heq]]
  exact verifyConsistency_of_consEval H e _ _ _ lo hi _ hv hn hlt
    (consLen_honest H e D.length D lo hi true rfl)
    (consEval_honest H e D.length D lo hi true _ rfl (genDom_of_valid hv hn hlt) (fun _ => rfl))

/-! ## Theorem 6: consistency soundness (PLANTS-09 §4.4.3) -/

theorem consistency_sound [DecidableEq α] (H : HashInput α → α) (e : α)
    (hinj : Function.Injective H) (p : List α) (n : Nat) (root : α) (lo hi : Nat)
    (h : α) (D : List ByteArray)
    (hacc : verifyConsistency H e p n root lo hi h = true)
    (hD : D.length = n) (hroot : root = mth H e D) :
    h = mth H e (slice D lo hi) := by
  classical
  apply Classical.byContradiction
  intro hbad
  obtain ⟨xy, _, hne, heq⟩ := consistency_find H e p n root lo hi h D hacc hD hroot hbad
  exact hne (hinj heq)

/-- Any accepted consistency proof has exactly the length of the spec's
proof. (Not in the brief: the analogue of `inclusion_length`.) -/
theorem consistency_length [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α)
    (hacc : verifyConsistency H e p n root lo hi h = true)
    (D : List ByteArray) (hD : D.length = n) :
    p.length = (subtreeProof H e lo hi D).length := by
  obtain ⟨hv, hn⟩ := verifyConsistency_pre' H e p n root lo hi h hacc
  by_cases heq : lo = hi
  · subst heq
    simp only [verifyConsistency, hv, hn, and_self, not_true_eq_false, ↓reduceIte,
      decide_eq_true_eq] at hacc
    simp [hacc.1, subtreeProof]
  have hlt : lo < hi := Nat.lt_of_le_of_ne hv.1 heq
  obtain ⟨_, _, hl, _⟩ := verifyConsistency_accepts H e p n root lo hi h hlt hacc
  rw [hl, show subtreeProof H e lo hi D = subtreeSubproof H e lo hi D true by
    simp [subtreeProof, heq], consLen_honest H e n D lo hi true hD]

/-- Verification succeeds only on step 1's preconditions. -/
theorem verifyConsistency_pre [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α)
    (hacc : verifyConsistency H e p n root lo hi h = true) :
    Valid lo hi ∧ hi ≤ n := by
  exact verifyConsistency_pre' H e p n root lo hi h hacc

/-! ## Theorem 7: classic wrappers (RFC 9162 §2.1.3, §2.1.4)

Completeness and soundness of `verify_inclusion_proof` and
`verify_consistency_proof`, including `m = 0` (empty proof, `m_hash =
HASH()`) and `m = n`. Then agreement with the literal RFC 9162 procedures on
the RFC's domain, and the two generator identities -09 §4.4.1 claims. -/

theorem verifyInclusionProof_complete [DecidableEq α] (H : HashInput α → α) (e : α)
    (D : List ByteArray) (i : Nat) (hi : i < D.length) :
    verifyInclusionProof H (path H e i D) D.length (mth H e D) i (H (.leaf D[i])) = true := by
  have := inclusion_complete H e D 0 D.length i (valid_zero _) (Nat.le_refl _) (Nat.zero_le _) hi
  rw [Nat.sub_zero, slice_zero_length] at this
  simp only [verifyInclusionProof, verifyInclusion]
  rw [this]
  simp

theorem verifyInclusionProof_sound [DecidableEq α] (H : HashInput α → α) (e : α)
    (hinj : Function.Injective H) (p : List α) (n : Nat) (root : α) (i : Nat) (h : α)
    (D : List ByteArray) (hacc : verifyInclusionProof H p n root i h = true)
    (hD : D.length = n) (hroot : root = mth H e D) :
    ∃ hlt : i < D.length, h = H (.leaf D[i]) := by
  simp only [verifyInclusionProof, verifyInclusion] at hacc
  split at hacc
  · cases hacc
  rename_i ex hex
  simp only [decide_eq_true_eq] at hacc
  subst hacc
  obtain ⟨hlt, hh⟩ := inclusion_sound H e hinj p 0 n i h root D hex hroot (by omega)
  simp only [Nat.sub_zero] at hlt hh
  exact ⟨hlt, hh⟩

theorem verifyConsistencyProof_complete [DecidableEq α] (H : HashInput α → α) (e : α)
    (D : List ByteArray) (m : Nat) (hm : m ≤ D.length) :
    verifyConsistencyProof H e (subtreeProof H e 0 m D) D.length (mth H e D) m
        (mth H e (D.take m)) = true := by
  have := consistency_complete H e D 0 m (valid_zero m) hm
  rwa [slice_zero] at this

theorem verifyConsistencyProof_sound [DecidableEq α] (H : HashInput α → α) (e : α)
    (hinj : Function.Injective H) (p : List α) (n : Nat) (root : α) (m : Nat) (mh : α)
    (D : List ByteArray) (hacc : verifyConsistencyProof H e p n root m mh = true)
    (hD : D.length = n) (hroot : root = mth H e D) :
    m ≤ n ∧ mh = mth H e (D.take m) := by
  have hpre := verifyConsistency_pre' H e p n root 0 m mh hacc
  have := consistency_sound H e hinj p n root 0 m mh D hacc hD hroot
  rw [slice_zero] at this
  exact ⟨hpre.2, this⟩

/-- RFC 9162 §2.1.3.2 is the -09 wrapper, on every input. -/
theorem rfcVerifyInclusion_eq [DecidableEq α] (H : HashInput α → α) (p : List α)
    (n : Nat) (root : α) (i : Nat) (h : α) :
    rfcVerifyInclusion H i n h p root = verifyInclusionProof H p n root i h := by
  exact rfcVerifyInclusion_eq' H p n root i h

/-- RFC 9162 §2.1.4.2 is the -09 wrapper on its domain `0 < first < second`. -/
theorem rfcVerifyConsistency_eq [DecidableEq α] (H : HashInput α → α) (e : α)
    (p : List α) (m n : Nat) (mh root : α) (h0 : 0 < m) (hmn : m < n) :
    rfcVerifyConsistency H m n mh root p = verifyConsistencyProof H e p n root m mh := by
  exact rfcVerifyConsistency_eq' H e p m n mh root h0 hmn

/-- -09 §4.4.1: `SUBTREE_PROOF(0, end, D_n) = PROOF(end, D_n)`. -/
theorem rfcProof_eq (H : HashInput α → α) (e : α) (m : Nat) (D : List ByteArray)
    (h0 : 0 < m) (hm : m ≤ D.length) :
    rfcProof H e m D = subtreeProof H e 0 m D := by
  unfold rfcProof subtreeProof
  rw [ite_eq_right (by omega)]
  exact rfcSubproof_eq H e D.length D m true rfl h0 hm

/-- -09 §4.4.1: `SUBTREE_PROOF(start, start + 1, D_n) = PATH(start, D_n)`. -/
theorem path_eq_subtreeProof (H : HashInput α → α) (e : α) (i : Nat) (D : List ByteArray)
    (hi : i < D.length) :
    subtreeProof H e i (i + 1) D = path H e i D := by
  rw [subtreeProof, ite_eq_right (by omega)]
  exact path_eq_subtreeSubproof H e D.length D i rfl hi

/-! ## Theorem 8: subtrees are tree nodes (PLANTS-09 Appendix B.2)

A full subtree's root is always a node, and a partial subtree's root is a
node iff `end = n`. Otherwise (the fringe case) `[lo, hi)` is a
right-truncation of the node `[lo, min(lo + BIT_CEIL(hi - lo), n))`. -/

theorem isNode_valid (n lo hi : Nat) (h : IsNode n lo hi) :
    Valid lo hi ∧ lo < hi ∧ hi ≤ n := by
  exact isNode_valid' n lo hi h

theorem isNode_iff (n lo hi : Nat) (hv : Valid lo hi) (hlt : lo < hi) (hn : hi ≤ n) :
    IsNode n lo hi ↔ (IsPow2 (hi - lo) ∨ hi = n) := by
  exact isNode_iff' n lo hi hv hlt hn

theorem isNode_fringe (n lo hi : Nat) (hv : Valid lo hi) (hlt : lo < hi) (hn : hi ≤ n) :
    IsNode n lo (min (lo + bitCeil (hi - lo)) n) := by
  exact isNode_fringe' n lo hi hv hlt hn

/-! ## Theorem 9 (optional): the `u64` bridge

On every 64-bit input, the `BitVec 64` transliterations of the Rust agree
with the `Nat` model. -/

theorem rustSubtreeNew_eq (lo hi : BitVec 64) :
    rustSubtreeNew lo hi = (subtreeNew lo.toNat hi.toNat).isSome := by
  exact rustSubtreeNew_eq' lo hi

theorem rustSplitInterval_eq (lo hi : BitVec 64) :
    (rustSplitInterval lo hi).map subtreePairToNat = splitInterval lo.toNat hi.toNat := by
  exact rustSplitInterval_eq' lo hi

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
  match hf : consFind H e (i - lo) (i - lo + 1) D' true p h with
  | some xy => ⟨xy, by
      obtain ⟨xy', hxy', hne, heq⟩ := inclusion_find H e p lo hi i h r D' heval hr hlen hbad
      rw [hf, Option.some.injEq] at hxy'
      subst hxy'
      exact ⟨hne, heq⟩⟩
  | none => False.elim (by
      obtain ⟨_, hxy', _⟩ := inclusion_find H e p lo hi i h r D' heval hr hlen hbad
      rw [hf] at hxy'
      cases hxy')

def consistencyCollision [DecidableEq α] (H : HashInput α → α) (e : α) (p : List α)
    (n : Nat) (root : α) (lo hi : Nat) (h : α) (D : List ByteArray)
    (hacc : verifyConsistency H e p n root lo hi h = true)
    (hD : D.length = n) (hroot : root = mth H e D)
    (hbad : h ≠ mth H e (slice D lo hi)) :
    { xy : HashInput α × HashInput α // xy.1 ≠ xy.2 ∧ H xy.1 = H xy.2 } :=
  match hf : consFind H e lo hi D true p h with
  | some xy => ⟨xy, by
      obtain ⟨xy', hxy', hne, heq⟩ := consistency_find H e p n root lo hi h D hacc hD hroot hbad
      rw [hf, Option.some.injEq] at hxy'
      subst hxy'
      exact ⟨hne, heq⟩⟩
  | none => False.elim (by
      obtain ⟨_, hxy', _⟩ := consistency_find H e p n root lo hi h D hacc hD hroot hbad
      rw [hf] at hxy'
      cases hxy')

end Tlog
