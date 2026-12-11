import Tlog

/-!
# Brute-force checks of the theorem statements

Not proofs. Before proving anything, this evaluates every statement in
`Tlog.Theorems` on small inputs. It uses the injective free-algebra hash
`freeH`, with honest proofs and single mutations. A false statement shows up
here before anyone tries to prove it.

Run: `lake exe tlog-check`.
-/

open Tlog

namespace TlogCheck

abbrev Hs := FreeHash

instance : Inhabited Hs := ⟨.empty⟩

def H : HashInput Hs → Hs := freeH
def e : Hs := .empty

/-- Leaf data `d[i]`: two bytes, distinct for `i < 65536`. -/
def leafData (i : Nat) : ByteArray := ⟨#[UInt8.ofNat i, UInt8.ofNat (i / 256)]⟩

def tree (n : Nat) : List ByteArray := (List.range n).map leafData

/-- A second tree that differs from `tree n` only at index `j`. -/
def treeAlt (n j : Nat) : List ByteArray :=
  (List.range n).map fun i => if i = j then leafData (i + 50000) else leafData i

structure Counter where
  checks : Nat := 0
  failures : Nat := 0
  /-- How often a soundness hypothesis held (so the check was not vacuous). -/
  fired : Nat := 0
  /-- How often a soundness hypothesis held on a non-honest input. -/
  firedMutant : Nat := 0
  messages : Array String := #[]

abbrev M := StateT Counter IO

def check (ok : Bool) (msg : Unit → String) : M Unit := do
  modify fun c => { c with checks := c.checks + 1 }
  unless ok do
    modify fun c => { c with
      failures := c.failures + 1
      messages := if c.messages.size < 20 then c.messages.push (msg ()) else c.messages }

def fired : M Unit := modify fun c => { c with fired := c.fired + 1 }
def firedMutant : M Unit := modify fun c => { c with firedMutant := c.firedMutant + 1 }

/-- The leaves of a free-algebra hash term, left to right. If `r = MTH(D')`
then `D' = leavesOf r`, because `freeH` is injective; so checking
`mth H e (leavesOf r) = r` decides whether any such `D'` exists. -/
def leavesOf : Hs → List ByteArray
  | .empty => []
  | .leaf d => [d]
  | .node l r => leavesOf l ++ leavesOf r

def leafOf (D : List ByteArray) (i : Nat) : Option Hs := D[i]?.map fun d => H (.leaf d)

/-- Single mutations of a proof: drop, duplicate, or replace each element;
append; swap adjacent elements. -/
def mutations (p : List Hs) (extra : Hs) : List (List Hs) := Id.run do
  let mut out : List (List Hs) := [p ++ [extra], extra :: p]
  for j in List.range p.length do
    out := (p.eraseIdx j) :: out
    out := (p.take (j + 1) ++ p.drop j) :: out
    out := (p.set j extra) :: out
    if j + 1 < p.length then
      out := (p.take j ++ [p[j + 1]!, p[j]!] ++ p.drop (j + 2)) :: out
  return out

def validSubtrees (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).flatMap fun hi =>
    (List.range (hi + 1)).filterMap fun lo => if Valid lo hi then some (lo, hi) else none

def edgeValues : List Nat :=
  [0, 1, 2, 3, 5, 7, 9, 2 ^ 64 - 1, 2 ^ 64 - 2] ++
    (List.range 64).flatMap fun k => [2 ^ k - 1, 2 ^ k, 2 ^ k + 1]

/-! ## Definitions -/

def checkBits : M Unit := do
  for n in List.range 3000 do
    let b := bitCeil n
    check (decide (IsPow2 b) && n ≤ b && (b == 1 || b / 2 < n)) fun _ => s!"bitCeil {n}"
    if 1 < n then
      let k := largestPow2Lt n
      check (decide (IsPow2 k) && k < n && n ≤ 2 * k) fun _ => s!"largestPow2Lt {n}"
    if n ≠ 0 then
      let m := msbIndex n
      check (n.testBit m && (List.range 20).all fun j => !(m < j) || !n.testBit j)
        fun _ => s!"msbIndex {n}"
    for j in List.range 13 do
      let c := clearLowBits n j
      check ((List.range 20).all fun i => c.testBit i == (decide (j ≤ i) && n.testBit i))
        fun _ => s!"clearLowBits {n} {j}"
      match highestZeroBelow n j with
      | some b => check (b < j && !n.testBit b &&
            (List.range j).all fun c => !(b < c) || n.testBit c) fun _ => s!"hzb {n} {j}"
      | none => check ((List.range j).all fun c => n.testBit c) fun _ => s!"hzb none {n} {j}"

/-! ## Theorems 1, 2 -/

def checkSubtreeNew : M Unit := do
  for hi in List.range 300 do
    for lo in List.range 300 do
      check (subtreeNew lo hi == if Valid lo hi then some ⟨lo, hi⟩ else none)
        fun _ => s!"thm1 {lo} {hi}"
  for lo in edgeValues do
    for hi in edgeValues do
      check (subtreeNew lo hi == if Valid lo hi then some ⟨lo, hi⟩ else none)
        fun _ => s!"thm1 edge {lo} {hi}"
  -- PLANTS-09 Appendix C.2.1, and `test_new_subtree` in lib.rs.
  let valid := [(0, 2^47 + 1), (0, 2^48 - 1), (0, 2^62 + 1), (0, 2^63 - 1), (0, 2^63 + 1),
    (0, 2^64 - 1), (0, 1), (36, 39), (0, 0), (2^64 - 1, 2^64 - 1)]
  let invalid := [(2^46, 2^47 + 1), (2^46, 2^48 - 1), (2^61, 2^62 + 1), (2^61, 2^63 - 1),
    (2^62, 2^63 + 1), (2^62, 2^64 - 1), (39, 36), (123, 456)]
  for (lo, hi) in valid do
    check (subtreeNew lo hi).isSome fun _ => s!"C.2.1 valid {lo} {hi}"
  for (lo, hi) in invalid do
    check (subtreeNew lo hi).isNone fun _ => s!"C.2.1 invalid {lo} {hi}"

def thm2 (lo hi : Nat) : Bool :=
  let (l, r) := selectSubtrees lo hi
  decide (Valid l.lo l.hi) && decide (Valid r.lo r.hi) &&
  l.lo ≤ lo && lo ≤ l.hi && l.hi == r.lo && r.lo ≤ hi && hi == r.hi &&
  l.hi - l.lo ≤ bitCeil (hi - lo) && r.hi - r.lo ≤ bitCeil (hi - lo) &&
  (!(2 ≤ hi - lo) || (l.lo < l.hi && r.lo < r.hi))

def checkSplit : M Unit := do
  for hi in List.range 600 do
    for lo in List.range (hi + 1) do
      check (thm2 lo hi) fun _ => s!"thm2 {lo} {hi}"
  for lo in edgeValues do
    for hi in edgeValues do
      if lo ≤ hi then check (thm2 lo hi) fun _ => s!"thm2 edge {lo} {hi}"
  -- `test_subtrees_split_interval` in lib.rs, and PLANTS-09 Appendix C.2.4.
  let vectors : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
    [(9, 9, 9, 9, 9, 9), (123, 124, 123, 124, 124, 124), (1200, 1300, 1152, 1280, 1280, 1300),
     (64, 66, 64, 65, 65, 66), (5, 13, 4, 8, 8, 13), (7, 9, 7, 8, 8, 9),
     (0, 0x800000000000, 0, 0x400000000000, 0x400000000000, 0x800000000000),
     (0xfffffffffffe, 0xffffffffffff, 0xfffffffffffe, 0xffffffffffff, 0xffffffffffff,
      0xffffffffffff),
     (0x500000000000, 0xd00000000000, 0x400000000000, 0x800000000000, 0x800000000000,
      0xd00000000000),
     (0x7fffffffffff, 0x800000000001, 0x7fffffffffff, 0x800000000000, 0x800000000000,
      0x800000000001)]
  for (lo, hi, a, b, c, d) in vectors do
    check (selectSubtrees lo hi == (⟨a, b⟩, ⟨c, d⟩)) fun _ => s!"split vector {lo} {hi}"

/-! ## Theorems 3, 4 -/

def checkInclusion (N : Nat) : M Unit := do
  let D := tree N
  for (lo, hi) in validSubtrees N do
    let S := slice D lo hi
    for i in List.range' lo (hi - lo) do
      let p := path H e (i - lo) S
      let leaf := (leafOf D i).get!
      -- Theorem 3.
      check (evaluateInclusion H p lo hi i leaf == some (mth H e S))
        fun _ => s!"thm3 [{lo},{hi}) i={i}"
      -- Theorem 4, on mutations of the proof, the index, the subtree and the hash.
      let extra := H (.leaf (leafData 60000))
      let mut cases : List (List Hs × Nat × Nat × Nat × Hs) :=
        (p :: mutations p extra).map fun q => (q, lo, hi, i, leaf)
      for j in [i + 1, i - 1] do
        cases := (p, lo, hi, j, leaf) :: cases
        if let some l := leafOf D j then cases := (p, lo, hi, i, l) :: cases
      for (lo', hi') in validSubtrees (hi + 2) do
        if lo' ≤ i ∧ i < hi' ∧ (lo', hi') ≠ (lo, hi) then
          cases := (p, lo', hi', i, leaf) :: cases
      for (q, lo', hi', i', h') in cases do
        match evaluateInclusion H q lo' hi' i' h' with
        | none => pure ()
        | some r =>
          -- 4a: if r = MTH(D') for some D' of size hi' - lo', then h' is the
          -- leaf hash of D'[i' - lo']. Under freeH the only candidate is
          -- leavesOf r, so this covers every D'.
          let D' := leavesOf r
          if D'.length = hi' - lo' ∧ r = mth H e D' then
            fired
            if (q, lo', hi', i', h') ≠ (p, lo, hi, i, leaf) then firedMutant
            check (leafOf D' (i' - lo') == some h')
              fun _ => s!"thm4 [{lo'},{hi'}) i={i'} |q|={q.length}"
          -- 4b: the accepted proof has the spec's length.
          check (q.length == (path H e (i' - lo') (slice (tree hi') lo' hi')).length)
            fun _ => s!"thm4 length [{lo'},{hi'}) i={i'} |q|={q.length}"
          check (decide (Valid lo' hi' ∧ lo' ≤ i' ∧ i' < hi'))
            fun _ => s!"thm4 pre [{lo'},{hi'}) i={i'}"

/-! ## Theorems 5, 6 -/

def checkConsistency (N : Nat) : M Unit := do
  for n in List.range (N + 1) do
    let D := tree n
    let root := mth H e D
    for (lo, hi) in validSubtrees n do
      let p := subtreeProof H e lo hi D
      let h := mth H e (slice D lo hi)
      -- Theorem 5.
      check (verifyConsistency H e p n root lo hi h) fun _ => s!"thm5 n={n} [{lo},{hi})"
      -- Theorem 6, on mutations of the proof, n, the subtree, and the hashes.
      let extra := H (.leaf (leafData 60000))
      let mut cases : List (List Hs × Nat × Nat × Nat × Hs) :=
        (p :: mutations p extra).map fun q => (q, n, lo, hi, h)
      cases := (p, n, lo, hi, extra) :: (p, n, lo, hi, e) :: cases
      for n' in [n + 1, n - 1] do
        cases := (p, n', lo, hi, h) :: cases
      for (lo', hi') in validSubtrees n do
        if (lo', hi') ≠ (lo, hi) then
          cases := (p, n, lo', hi', h) :: (p, n, lo', hi', mth H e (slice D lo' hi')) :: cases
      for (q, n', lo', hi', h') in cases do
        for Dr in [tree n', treeAlt n' lo', treeAlt n' (hi' - 1), treeAlt n' hi'] do
          if verifyConsistency H e q n' (mth H e Dr) lo' hi' h' then
            fired
            if (q, n', lo', hi', h') ≠ (p, n, lo, hi, h) ∨ Dr ≠ D then firedMutant
            check (h' == mth H e (slice Dr lo' hi'))
              fun _ => s!"thm6 n={n'} [{lo'},{hi'}) |q|={q.length}"
            check (q.length == (subtreeProof H e lo' hi' Dr).length)
              fun _ => s!"thm6 length n={n'} [{lo'},{hi'}) |q|={q.length}"
            check (decide (Valid lo' hi' ∧ hi' ≤ n'))
              fun _ => s!"thm6 pre n={n'} [{lo'},{hi'})"


/-! ## Control flow, with a constant hash

Under the injective `freeH`, only honest proofs are accepted, so the
statements that hold for every `H` (the length theorems, the step-1
preconditions, and the RFC 9162 equivalences) are exercised only on honest
inputs above. With the constant hash `α := Unit`, every hash comparison
succeeds, and acceptance depends only on control flow. That checks those
statements for every proof length, including the truncated and extended
proofs of Appendix C.1.2/C.1.3 steps 3-4. -/

def uH : HashInput Unit → Unit := fun _ => ()

def checkControlFlow (N L : Nat) : M Unit := do
  for hi in List.range (N + 1) do
    for lo in List.range (hi + 2) do
      for i in List.range (hi + 2) do
        for len in List.range (L + 1) do
          let q := List.replicate len ()
          -- inclusion_length and evaluateInclusion_pre
          let acc := (evaluateInclusion uH q lo hi i ()).isSome
          let spec := decide (Valid lo hi ∧ lo ≤ i ∧ i < hi) &&
            len == (path uH () (i - lo) (tree (hi - lo))).length
          check (acc == spec) fun _ => s!"unit incl [{lo},{hi}) i={i} len={len}"
  for n in List.range (N + 1) do
    for hi in List.range (n + 2) do
      for lo in List.range (hi + 2) do
        for len in List.range (L + 1) do
          let q := List.replicate len ()
          -- consistency_length and verifyConsistency_pre
          let acc := verifyConsistency uH () q n () lo hi ()
          let spec := decide (Valid lo hi ∧ hi ≤ n) &&
            len == (subtreeProof uH () lo hi (tree n)).length
          check (acc == spec) fun _ => s!"unit cons n={n} [{lo},{hi}) len={len}"
    for len in List.range (L + 1) do
      let q := List.replicate len ()
      for i in List.range (n + 2) do
        -- rfcVerifyInclusion_eq
        check (rfcVerifyInclusion uH i n () q () == verifyInclusionProof uH q n () i ())
          fun _ => s!"unit rfc incl n={n} i={i} len={len}"
      for m in List.range n do
        -- rfcVerifyConsistency_eq, on 0 < m < n
        if 0 < m then
          check (rfcVerifyConsistency uH m n () () q == verifyConsistencyProof uH () q n () m ())
            fun _ => s!"unit rfc cons n={n} m={m} len={len}"

/-! ## Theorem 7 -/

def checkClassic (N : Nat) : M Unit := do
  for n in List.range (N + 1) do
    let D := tree n
    let root := mth H e D
    let extra := H (.leaf (leafData 60000))
    for i in List.range (n + 2) do
      let leaf := (leafOf D i).getD extra
      let p := path H e i D
      if i < n then
        check (verifyInclusionProof H p n root i leaf) fun _ => s!"thm7 incl complete {n} {i}"
        check (subtreeProof H e i (i + 1) D == p) fun _ => s!"thm7 path_eq {n} {i}"
      for q in p :: mutations p extra do
        for (i', h') in [(i, leaf), (i + 1, leaf), (i, extra)] do
          let v := verifyInclusionProof H q n root i' h'
          check (rfcVerifyInclusion H i' n h' q root == v)
            fun _ => s!"thm7 rfc incl eq {n} {i'} |q|={q.length}"
          if v then
            fired
            if q ≠ p ∨ (i', h') ≠ (i, leaf) then firedMutant
            check (leafOf D i' == some h') fun _ => s!"thm7 incl sound {n} {i'}"
    for m in List.range (n + 1) do
      let p := subtreeProof H e 0 m D
      let mh := mth H e (D.take m)
      check (verifyConsistencyProof H e p n root m mh) fun _ => s!"thm7 cons complete {n} {m}"
      if 0 < m then
        check (rfcProof H e m D == p) fun _ => s!"thm7 rfcProof {n} {m}"
      for q in p :: mutations p extra do
        for (m', mh') in [(m, mh), (m + 1, mh), (m - 1, mh), (m, extra), (m, e)] do
          let v := verifyConsistencyProof H e q n root m' mh'
          if 0 < m' ∧ m' < n then
            check (rfcVerifyConsistency H m' n mh' root q == v)
              fun _ => s!"thm7 rfc cons eq {n} {m'} |q|={q.length}"
          if v then
            fired
            if q ≠ p ∨ (m', mh') ≠ (m, mh) then firedMutant
            check (m' ≤ n && mh' == mth H e (D.take m')) fun _ => s!"thm7 cons sound {n} {m'}"

/-- Spec examples: RFC 9162 §2.1.5 and PLANTS-09 §4.3.1, §4.4.2. -/
def checkExamples : M Unit := do
  let D := tree 14
  let L (i : Nat) : Hs := H (.leaf (leafData i))
  let T (lo hi : Nat) : Hs := mth H e (slice D lo hi)
  -- RFC 9162 §2.1.5, tree of 7 leaves d0..d6 (a..f are leaves 0..5, j is leaf 6).
  let D7 := tree 7
  let (a, b, c, d, f, j) := (L 0, L 1, L 2, L 3, L 5, L 6)
  let (g, h, i, k) := (H (.node a b), H (.node c d), H (.node (L 4) f), H (.node (H (.node a b)) (H (.node c d))))
  let l := H (.node i j)
  check (path H e 0 D7 == [b, h, l]) fun _ => "RFC 9162 path d0"
  check (path H e 3 D7 == [c, g, l]) fun _ => "RFC 9162 path d3"
  check (path H e 4 D7 == [f, j, k]) fun _ => "RFC 9162 path d4"
  check (path H e 6 D7 == [i, k]) fun _ => "RFC 9162 path d6"
  check (rfcProof H e 3 D7 == [c, d, g, l]) fun _ => "RFC 9162 PROOF(3, D7)"
  check (rfcProof H e 4 D7 == [l]) fun _ => "RFC 9162 PROOF(4, D7)"
  check (rfcProof H e 6 D7 == [i, j, k]) fun _ => "RFC 9162 PROOF(6, D7)"
  -- PLANTS-09 §4.3.1: entry 10 of [8, 13).
  check (path H e (10 - 8) (slice D 8 13) == [L 11, T 8 10, L 12]) fun _ => "-09 §4.3.1"
  -- PLANTS-09 §4.4.2: [4, 8) and [8, 13) in a tree of size 14.
  check (subtreeProof H e 4 8 D == [T 0 4, T 8 14]) fun _ => "-09 §4.4.2 [4,8)"
  check (subtreeProof H e 8 13 D == [L 12, L 13, T 8 12, T 0 8]) fun _ => "-09 §4.4.2 [8,13)"

/-! ## Theorem 8 -/

/-- Enumerates the nodes of the tree over `n` leaves, mirroring `IsNode`. -/
def nodesOf (n : Nat) : List (Nat × Nat) :=
  if n = 0 then [] else go n 0 n
where
  go : Nat → Nat → Nat → List (Nat × Nat)
    | 0, _, _ => []
    | fuel + 1, lo, hi =>
      if hi - lo ≤ 1 then [(lo, hi)]
      else
        let k := largestPow2Lt (hi - lo)
        (lo, hi) :: (go fuel lo (lo + k) ++ go fuel (lo + k) hi)

def checkNodes (N : Nat) : M Unit := do
  for n in List.range (N + 1) do
    let nodes := nodesOf n
    for (lo, hi) in nodes do
      check (decide (Valid lo hi) && lo < hi && hi ≤ n) fun _ => s!"thm8 valid {n} [{lo},{hi})"
    for (lo, hi) in validSubtrees n do
      if lo < hi then
        check (nodes.contains (lo, hi) == (decide (IsPow2 (hi - lo)) || hi == n))
          fun _ => s!"thm8 iff {n} [{lo},{hi})"
        check (nodes.contains (lo, min (lo + bitCeil (hi - lo)) n))
          fun _ => s!"thm8 fringe {n} [{lo},{hi})"

/-! ## Theorem 9 -/

def checkU64 : M Unit := do
  -- A small LCG for extra pseudo-random 64-bit pairs.
  let mut x : Nat := 0x9e3779b97f4a7c15
  let mut randoms : List Nat := []
  for _ in List.range 400 do
    x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    randoms := x :: (x >>> (x % 64)) :: randoms
  let vals := edgeValues ++ randoms
  for lo in vals do
    for hi in vals do
      let blo := BitVec.ofNat 64 lo
      let bhi := BitVec.ofNat 64 hi
      check (rustSubtreeNew blo bhi == (subtreeNew blo.toNat bhi.toNat).isSome)
        fun _ => s!"thm9 new {lo} {hi}"
      check ((rustSplitInterval blo bhi).map subtreePairToNat ==
          splitInterval blo.toNat bhi.toNat)
        fun _ => s!"thm9 split {lo} {hi}"

/-! ## The known `n = 0` divergence (reported, not asserted) -/

def checkEmptyTreeDivergence : M Unit := do
  -- -09 §4.4.3 step 2 does not look at root_hash; lib.rs additionally requires
  -- root_hash == EMPTY_HASH when n == 0.
  let other := H (.leaf (leafData 1))
  check (verifyConsistency H e [] 0 other 0 0 e) fun _ => "-09 accepts n=0 with any root"


/-! ## Appendix C.1 dump

Prints the inputs to the PLANTS-09 Appendix C.1 accumulated vectors with
symbolic hashes: each hash is the leaf interval `[a,b)` it is the MTH of.
`H` merges adjacent intervals only at a split that satisfies RFC 9162's
`k < n ≤ 2k` (checked with `IsPow2`, independently of `largestPow2Lt`), and
yields `BAD` otherwise. `scripts/c1_vectors.py` turns intervals into SHA-256
hashes and compares the rolling hashes with the spec. -/

inductive Sym where
  | iv (a b : Nat)
  | empty
  | bad
  deriving DecidableEq, Inhabited

def Sym.render : Sym → String
  | .iv a b => s!"[{a},{b})"
  | .empty => "E"
  | .bad => "BAD"

def symH : HashInput Sym → Sym
  | .leaf d => let i := (d.data[0]?.getD 0).toNat; .iv i (i + 1)
  | .node (.iv a b) (.iv b' c) =>
    if b = b' ∧ IsPow2 (b - a) ∧ b - a < c - a ∧ c - a ≤ 2 * (b - a) then .iv a c else .bad
  | .node _ _ => .bad

def c1Tree (n : Nat) : List ByteArray := (List.range n).map fun i => ⟨#[UInt8.ofNat i]⟩

def dumpC1 : IO Unit := do
  let D := c1Tree 130
  let out ← IO.getStdout
  let fmt (l : List Sym) : String := String.join (l.map fun h => " " ++ h.render)
  for hi in List.range 131 do
    for lo in List.range (hi + 1) do
      if Valid lo hi then
        out.putStrLn s!"C1 {lo} {hi}{fmt [mth symH .empty (slice D lo hi)]}"
        for i in List.range' lo (hi - lo) do
          out.putStrLn s!"C2 {i} {lo} {hi}{fmt (path symH .empty (i - lo) (slice D lo hi))}"
      let (l, r) := selectSubtrees lo hi
      out.putStrLn s!"C4 {l.lo} {l.hi} {r.lo} {r.hi}"
  for n in List.range 131 do
    for hi in List.range (n + 1) do
      for lo in List.range (hi + 1) do
        if Valid lo hi then
          out.putStrLn s!"C3 {lo} {hi} {n}{fmt (subtreeProof symH .empty lo hi (c1Tree n))}"

end TlogCheck

open TlogCheck in
def main (args : List String) : IO UInt32 := do
  if args == ["--dump-c1"] then
    dumpC1
    return 0
  let sections : List (String × M Unit) := [
    ("definitions", checkBits),
    ("theorem 1", checkSubtreeNew),
    ("theorem 2", checkSplit),
    ("theorems 3-4", checkInclusion 40),
    ("theorems 5-6", checkConsistency 34),
    ("theorem 7", checkClassic 34),
    ("control flow, constant hash", checkControlFlow 40 12),
    ("spec examples", checkExamples),
    ("theorem 8", checkNodes 70),
    ("theorem 9", checkU64),
    ("n = 0 divergence", checkEmptyTreeDivergence)]
  let mut total := 0
  let mut failed := 0
  for (name, act) in sections do
    let start ← IO.monoMsNow
    let ((), c) ← act.run {}
    let stop ← IO.monoMsNow
    IO.println s!"{name}: {c.checks} checks, {c.failures} failures, soundness hypotheses held {c.fired} times ({c.firedMutant} on non-honest inputs) ({stop - start} ms)"
    for m in c.messages do IO.println s!"  FAIL {m}"
    total := total + c.checks
    failed := failed + c.failures
  IO.println s!"total: {total} checks, {failed} failures"
  return if failed = 0 then 0 else 1
