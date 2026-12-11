import Std.Data.HashMap
import TlogOracle.Protocol

/-!
# `tlog-oracle --self-test`

Checks the oracle against independent references. Every model call goes
through `TlogOracle.handle`, the same code the JSON protocol runs, except where
noted. Exits nonzero on any failure.

1. SHA-256 and SHA-384 against the FIPS 180-4 example messages (`""`, `"abc"`,
   the 448-bit and 896-bit messages, one million `'a'`). The digests were
   produced with Python's `hashlib` and `shasum`, and agree with the NIST
   example values.
2. `mth` on a three-leaf tree, both hashes (the SHA-384 value is also in
   `crates/tlog_core/src/lib.rs`).
3. The large subtree vectors, `crates/tlog_core/tests/vectors/large_*.json`
   (SHA-256), through the inclusion and consistency verifiers, with the
   negative obligations of PLANTS-09 C.2.2/C.2.3 (truncate, extend, flip). The
   vectors are for trees of up to 2^48 leaves, so they cannot exercise `mth`.
4. PLANTS-09 Appendix C.1 with real SHA-256: the four rolling hashes, and every
   proof in C.1.2 and C.1.3 through the verifiers, with the C.1 negative
   obligations.
5. PLANTS-09 Appendix C.2.1 and C.2.4 through `subtree_new` and `split_interval`.
6. Honest proofs with the model's own generators (`path`, `subtreeProof`),
   verified, for both hashes.

Appendix C.1 proofs are generated with a symbolic hash (a leaf interval
`[a,b)` stands for `MTH(D[a:b])`, as in `TlogCheck`), then each symbol is
replaced by the model's `mth` of that interval under real SHA-256 and memoized.
That keeps C.1.3 (about 10^5 proofs) fast. Step 4 also checks, for `n ≤ 33`,
that the generators under real SHA-256 give exactly the mapped symbolic proofs.
-/

open Lean Tlog TlogOracle

namespace TlogOracle.SelfTest

structure Ctx where
  checks : IO.Ref Nat
  failures : IO.Ref Nat

def Ctx.new : IO Ctx := return { checks := ← IO.mkRef 0, failures := ← IO.mkRef 0 }

def Ctx.check (c : Ctx) (ok : Bool) (msg : Unit → String) : IO Unit := do
  c.checks.modify (· + 1)
  unless ok do
    let k ← c.failures.modifyGet fun k => (k, k + 1)
    if k < 30 then IO.eprintln s!"FAIL: {msg ()}"

def flipBit (h : ByteArray) : ByteArray := h.set! 0 (h.get! 0 ^^^ 1)

/-- A hash not equal to anything the tests produce. -/
def junk (m : Model) : ByteArray := m.H (.leaf "junk".toUTF8)

def req (op : String) (fs : List (String × Json)) : Json :=
  Json.mkObj (("op", Json.str op) :: fs)

def hexArr (l : List ByteArray) : Json := Json.arr (l.toArray.map hexJson)

def accepted (j : Json) : Bool := (j.getObjValAs? Bool "accept").toOption == some true

def respHash (j : Json) : Option String := (j.getObjValAs? String "hash").toOption

/-! ### Verifier requests -/

def inclReq (proof : List ByteArray) (lo hi idx : Nat) (entry sub : ByteArray) : Json :=
  req "verify_subtree_inclusion_proof"
    [("proof", hexArr proof), ("lo", u64Json lo), ("hi", u64Json hi), ("index", u64Json idx),
     ("entry_hash", hexJson entry), ("subtree_hash", hexJson sub)]

def evalReq (proof : List ByteArray) (lo hi idx : Nat) (entry : ByteArray) : Json :=
  req "evaluate_subtree_inclusion_proof"
    [("proof", hexArr proof), ("lo", u64Json lo), ("hi", u64Json hi), ("index", u64Json idx),
     ("entry_hash", hexJson entry)]

def consReq (proof : List ByteArray) (n : Nat) (root : ByteArray) (lo hi : Nat)
    (sub : ByteArray) : Json :=
  req "verify_subtree_consistency_proof"
    [("proof", hexArr proof), ("n", u64Json n), ("root_hash", hexJson root),
     ("lo", u64Json lo), ("hi", u64Json hi), ("subtree_hash", hexJson sub)]

def classicInclReq (proof : List ByteArray) (size : Nat) (root : ByteArray) (idx : Nat)
    (leaf : ByteArray) : Json :=
  req "verify_inclusion_proof"
    [("proof", hexArr proof), ("tree_size", u64Json size), ("root_hash", hexJson root),
     ("leaf_index", u64Json idx), ("leaf_hash", hexJson leaf)]

def classicConsReq (proof : List ByteArray) (n : Nat) (root : ByteArray) (mm : Nat)
    (mh : ByteArray) : Json :=
  req "verify_consistency_proof"
    [("proof", hexArr proof), ("n", u64Json n), ("root_hash", hexJson root),
     ("m", u64Json mm), ("m_hash", hexJson mh)]

/-- An honest inclusion case must be accepted, evaluate to `sub`, and survive
none of: a truncated proof, an extended proof, a flipped subtree hash. -/
def checkInclusion (c : Ctx) (m : Model) (label : String) (proof : List ByteArray)
    (lo hi idx : Nat) (entry sub : ByteArray) : IO Unit := do
  c.check (accepted (handle m (inclReq proof lo hi idx entry sub))) fun _ =>
    s!"{label}: honest inclusion proof rejected"
  c.check (respHash (handle m (evalReq proof lo hi idx entry)) == some (Sha2.toHex sub)) fun _ =>
    s!"{label}: evaluation did not return the subtree hash"
  unless proof.isEmpty do
    c.check (!accepted (handle m (inclReq proof.dropLast lo hi idx entry sub))) fun _ =>
      s!"{label}: truncated inclusion proof accepted"
  c.check (!accepted (handle m (inclReq (proof ++ [junk m]) lo hi idx entry sub))) fun _ =>
    s!"{label}: extended inclusion proof accepted"
  c.check (!accepted (handle m (inclReq proof lo hi idx entry (flipBit sub)))) fun _ =>
    s!"{label}: inclusion proof accepted for a flipped subtree hash"

def checkConsistency (c : Ctx) (m : Model) (label : String) (proof : List ByteArray)
    (n : Nat) (root : ByteArray) (lo hi : Nat) (sub : ByteArray) : IO Unit := do
  c.check (accepted (handle m (consReq proof n root lo hi sub))) fun _ =>
    s!"{label}: honest consistency proof rejected"
  unless proof.isEmpty do
    c.check (!accepted (handle m (consReq proof.dropLast n root lo hi sub))) fun _ =>
      s!"{label}: truncated consistency proof accepted"
  c.check (!accepted (handle m (consReq (proof ++ [junk m]) n root lo hi sub))) fun _ =>
    s!"{label}: extended consistency proof accepted"
  c.check (!accepted (handle m (consReq proof n root lo hi (flipBit sub)))) fun _ =>
    s!"{label}: consistency proof accepted for a flipped subtree hash"
  if lo != hi then
    c.check (!accepted (handle m (consReq proof n (flipBit root) lo hi sub))) fun _ =>
      s!"{label}: consistency proof accepted for a flipped root"

/-! ### 1. SHA-2 -/

def millionA : ByteArray := ⟨Array.replicate 1000000 97⟩

def nistVectors : List (String × ByteArray × String × String) :=
  [("\"\"", ByteArray.empty,
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b"),
   ("\"abc\"", "abc".toUTF8,
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
    "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"),
   ("448-bit message",
    "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8,
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
    "3391fdddfc8dc7393707a65b1b4709397cf8b1d162af05abfe8f450de5f36bc6b0455a8520bc4e6f5fe95b1fe3c8452b"),
   ("896-bit message",
    ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopq" ++
      "klmnopqrlmnopqrsmnopqrstnopqrstu").toUTF8,
    "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
    "09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712fcc7c71a557e2db966c3e9fa91746039"),
   ("one million 'a'", millionA,
    "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
    "9d0e1809716474cb086e834e310a4a1ced149e9c00f248527972cec5704c2a5b07b8b3dc38ecc4ebae97ddd87f3d8985")]

def testSha (c : Ctx) : IO Unit := do
  for (name, msg, d256, d384) in nistVectors do
    c.check (Sha2.toHex (Sha2.sha256 msg) == d256) fun _ => s!"SHA-256 {name}"
    c.check (Sha2.toHex (Sha2.sha384 msg) == d384) fun _ => s!"SHA-384 {name}"

/-! ### 2. mth -/

def testMth (c : Ctx) : IO Unit := do
  let abc : List Json := ["61", "62", "63"].map Json.str
  let go (a : HashAlg) (want : String) : IO Unit := do
    let r := handle (Model.ofAlg a) (req "mth" [("leaves", Json.arr abc.toArray)])
    c.check (respHash r == some want) fun _ => s!"mth([a,b,c]) {r.compress}"
  go .sha256 "36642e73c2540ab121e3a6bf9545b0a24982cd830eb13d3cd19de3ce6c021ec1"
  go .sha384 "f558be2464938cd3266e7a25cc876fd6697768c8a8d312fb7013d006ab98686937d89ad92547b429ad69264c11fc538b"
  let r := handle (Model.ofAlg .sha256) (req "mth" [("leaves", Json.arr #[])])
  c.check (respHash r == some (Sha2.toHex (Sha2.sha256 ByteArray.empty))) fun _ => "mth([])"

/-! ### 3. Large vectors -/

def b64val (ch : Char) : Option Nat :=
  if 'A' ≤ ch ∧ ch ≤ 'Z' then some (ch.toNat - 65)
  else if 'a' ≤ ch ∧ ch ≤ 'z' then some (ch.toNat - 71)
  else if '0' ≤ ch ∧ ch ≤ '9' then some (ch.toNat + 4)
  else if ch == '+' then some 62
  else if ch == '/' then some 63
  else none

def b64decode (s : String) : Option ByteArray := Id.run do
  let mut acc := 0
  let mut bits := 0
  let mut out := ByteArray.empty
  for ch in s.toList do
    if ch == '=' then break
    match b64val ch with
    | none => return none
    | some v =>
      acc := (acc <<< 6) ||| v
      bits := bits + 6
      if bits ≥ 8 then
        bits := bits - 8
        out := out.push (UInt8.ofNat ((acc >>> bits) % 256))
        acc := acc % (1 <<< bits)
  return some out

def chunks32 (b : ByteArray) : List ByteArray :=
  (List.range (b.size / 32)).map fun i => b.extract (32 * i) (32 * i + 32)

def strField (j : Json) (k : String) : IO String := do
  match j.getObjValAs? String k with
  | .ok s => pure s
  | .error e => throw (IO.userError s!"vector field {k}: {e}")

def hashField (j : Json) (k : String) : IO ByteArray := do
  match b64decode (← strField j k) with
  | some b => pure b
  | none => throw (IO.userError s!"vector field {k}: bad base64")

def natField (j : Json) (k : String) : IO Nat := do
  match (← strField j k).toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"vector field {k}: bad number")

def loadVectors (dir file : String) : IO (Array Json) := do
  let txt ← IO.FS.readFile s!"{dir}/{file}"
  match Json.parse txt >>= (·.getArr?) with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{file}: {e}")

def testLarge (c : Ctx) (dir : String) : IO Unit := do
  let m := Model.ofAlg .sha256
  let incl ← loadVectors dir "large_inclusion_proofs.json"
  c.check (incl.size == 24) fun _ => s!"expected 24 inclusion vectors, got {incl.size}"
  for v in incl do
    let idx ← natField v "Index"
    let lo ← natField v "Start"
    let hi ← natField v "End"
    let entry ← hashField v "EntryHash"
    let sub ← hashField v "SubtreeHash"
    let proof := chunks32 (← hashField v "Proof")
    let label := s!"large inclusion {idx} [{lo}, {hi})"
    checkInclusion c m label proof lo hi idx entry sub
    -- Through the text protocol, as the Rust test sends it.
    let line := (inclReq proof lo hi idx entry sub).compress
    c.check ((Json.parse (handleLine m line) >>= (·.getObjValAs? Bool "accept")).toOption == some true)
      fun _ => s!"{label}: text protocol"
    if lo == 0 then
      c.check (accepted (handle m (classicInclReq proof hi sub idx entry))) fun _ =>
        s!"{label}: verify_inclusion_proof"
      c.check (!accepted (handle m (classicInclReq proof hi (flipBit sub) idx entry))) fun _ =>
        s!"{label}: verify_inclusion_proof accepted a flipped root"
  let cons ← loadVectors dir "large_consistency_proofs.json"
  c.check (cons.size == 21) fun _ => s!"expected 21 consistency vectors, got {cons.size}"
  for v in cons do
    let lo ← natField v "Start"
    let hi ← natField v "End"
    let n ← natField v "TreeSize"
    let sub ← hashField v "SubtreeHash"
    let root ← hashField v "TreeHash"
    let proof := chunks32 (← hashField v "Proof")
    let label := s!"large consistency [{lo}, {hi}) {n}"
    checkConsistency c m label proof n root lo hi sub
    if lo == 0 then
      c.check (accepted (handle m (classicConsReq proof n root hi sub))) fun _ =>
        s!"{label}: verify_consistency_proof"

/-! ### 4. Appendix C.1 -/

inductive Sym where
  | iv (a b : Nat)
  | empty
  | bad
  deriving DecidableEq, Inhabited

/-- Merges adjacent intervals only at a split that satisfies RFC 9162's
`k < n ≤ 2k` (checked with `IsPow2`, independently of `largestPow2Lt`). -/
def symH : HashInput Sym → Sym
  | .leaf d => let i := (d.data[0]?.getD 0).toNat; .iv i (i + 1)
  | .node (.iv a b) (.iv b' c) =>
    if b = b' ∧ IsPow2 (b - a) ∧ b - a < c - a ∧ c - a ≤ 2 * (b - a) then .iv a c else .bad
  | .node _ _ => .bad

/-- `d[i] = bytes([i])`, Appendix C.1. -/
def c1Tree (n : Nat) : List ByteArray := (List.range n).map fun i => ⟨#[UInt8.ofNat i]⟩

/-- Real SHA-256 value of a symbol: the model's `mth` of the interval, memoized. -/
structure Realizer where
  m : Model
  memo : IO.Ref (Std.HashMap (Nat × Nat) ByteArray)
  D : List ByteArray

def Realizer.mthOf (r : Realizer) (a b : Nat) : IO ByteArray := do
  match (← r.memo.get)[(a, b)]? with
  | some h => pure h
  | none =>
    let h := mth r.m.H r.m.e (slice r.D a b)
    r.memo.modify (·.insert (a, b) h)
    pure h

def Realizer.real (r : Realizer) : Sym → IO ByteArray
  | .iv a b => r.mthOf a b
  | .empty => pure r.m.e
  | .bad => throw (IO.userError "symbolic hash is BAD")

def Realizer.realList (r : Realizer) (l : List Sym) : IO (List ByteArray) := l.mapM r.real

def hexLine (hs : List ByteArray) : String :=
  String.join (hs.map fun h => " " ++ Sha2.toHex h)

def testC1 (c : Ctx) : IO Unit := do
  let m := Model.ofAlg .sha256
  let rz : Realizer := { m, memo := ← IO.mkRef {}, D := c1Tree 130 }
  let Dsym := c1Tree 130
  let b1 ← IO.mkRef ByteArray.empty
  let b2 ← IO.mkRef ByteArray.empty
  let b3 ← IO.mkRef ByteArray.empty
  let b4 ← IO.mkRef ByteArray.empty
  let emit (r : IO.Ref ByteArray) (s : String) : IO Unit := r.modify (· ++ s.toUTF8)
  let mut incl := 0
  let mut cons := 0
  for hi in List.range 131 do
    for lo in List.range (hi + 1) do
      let (l, r) := selectSubtrees lo hi
      emit b4 s!"[{l.lo}, {l.hi}) [{r.lo}, {r.hi})\n"
      let spl := handle m (req "split_interval" [("lo", u64Json lo), ("hi", u64Json hi)])
      c.check (spl == Json.mkObj [("op", "split_interval"), ("accept", true),
          ("left", subtreeJson l), ("right", subtreeJson r)]) fun _ => s!"split [{lo}, {hi})"
      unless decide (Valid lo hi) do continue
      let sub ← rz.mthOf lo hi
      emit b1 s!"[{lo}, {hi}) {Sha2.toHex sub}\n"
      c.check (respHash (handle m (req "mth"
          [("leaves", hexArr ((slice Dsym lo hi).map fun d => d))])) == some (Sha2.toHex sub))
        fun _ => s!"mth leaves [{lo}, {hi})"
      for idx in List.range' lo (hi - lo) do
        let proof ← rz.realList (path symH .empty (idx - lo) (slice Dsym lo hi))
        emit b2 s!"{idx} [{lo}, {hi}){hexLine proof}\n"
        let entry ← rz.mthOf idx (idx + 1)
        checkInclusion c m s!"C.1.2 {idx} [{lo}, {hi})" proof lo hi idx entry sub
        incl := incl + 1
  for n in List.range 131 do
    let root ← rz.mthOf 0 n
    for hi in List.range (n + 1) do
      for lo in List.range (hi + 1) do
        unless decide (Valid lo hi) do continue
        let proof ← rz.realList (subtreeProof symH .empty lo hi (c1Tree n))
        emit b3 s!"[{lo}, {hi}) {n}{hexLine proof}\n"
        let sub ← if lo == hi then pure m.e else rz.mthOf lo hi
        checkConsistency c m s!"C.1.3 [{lo}, {hi}) {n}" proof n root lo hi sub
        cons := cons + 1
        if n ≤ 33 then
          let direct := subtreeProof m.H m.e lo hi (c1Tree n)
          c.check (direct == proof) fun _ => s!"C.1.3 [{lo}, {hi}) {n}: generator vs symbolic"
  IO.println s!"  C.1.2: {incl} proofs, C.1.3: {cons} proofs"
  for (name, r, want) in [("C.1.1", b1, "b82806ad4265bb151c1119c0f4db437bb4d1a1f887b3a7fba1cd4ebf552e3e81"),
      ("C.1.2", b2, "ac2a8f989e44d99e399db448050ff5f19757df53cfb716aa81015d3955d8163f"),
      ("C.1.3", b3, "10fa99b37bf9bf9ffa26b412fbd98bd75363256d0b75d61bc4538b9c9c5a0a74"),
      ("C.1.4", b4, "7fd9c8b926e9d2b5cf831560e8ce295a5ef97ad5c5ede4ea0dea28a8c8fc8bb0")] do
    let got := Sha2.toHex (Sha2.sha256 (← r.get))
    c.check (got == want) fun _ => s!"{name} rolling hash {got}, expected {want}"
  -- Cross-check the generators under real SHA-256 on small trees.
  for n in List.range 34 do
    let D := c1Tree n
    for i in List.range n do
      let proof := path m.H m.e i D
      c.check (accepted (handle m (classicInclReq proof n (mth m.H m.e D) i (mth m.H m.e [D[i]!]))))
        fun _ => s!"honest classic inclusion {i}/{n}"

/-! ### 5. Appendix C.2.1 and C.2.4 -/

def twoPow (k : Nat) : Nat := 2 ^ k

def testC2 (c : Ctx) : IO Unit := do
  let m := Model.ofAlg .sha256
  let valid := [(0, twoPow 47 + 1), (0, twoPow 48 - 1), (0, twoPow 62 + 1), (0, twoPow 63 - 1),
    (0, twoPow 63 + 1), (0, twoPow 64 - 1)]
  let invalid := [(twoPow 46, twoPow 47 + 1), (twoPow 46, twoPow 48 - 1),
    (twoPow 61, twoPow 62 + 1), (twoPow 61, twoPow 63 - 1), (twoPow 62, twoPow 63 + 1),
    (twoPow 62, twoPow 64 - 1)]
  for (lo, hi) in valid do
    c.check (accepted (handle m (req "subtree_new" [("lo", u64Json lo), ("hi", u64Json hi)])))
      fun _ => s!"C.2.1 valid [{lo}, {hi})"
  for (lo, hi) in invalid do
    c.check (!accepted (handle m (req "subtree_new" [("lo", u64Json lo), ("hi", u64Json hi)])))
      fun _ => s!"C.2.1 invalid [{lo}, {hi})"
  -- C.2.4: (start, end, left_start, left_end, right_start, right_end)
  let cover : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
    [(0x0, 0x800000000000, 0x0, 0x400000000000, 0x400000000000, 0x800000000000),
     (0x500000000000, 0xd00000000000, 0x400000000000, 0x800000000000, 0x800000000000,
      0xd00000000000),
     (0x7fffffffffff, 0x800000000001, 0x7fffffffffff, 0x800000000000, 0x800000000000,
      0x800000000001),
     (0xfffffffffffe, 0xffffffffffff, 0xfffffffffffe, 0xffffffffffff, 0xffffffffffff,
      0xffffffffffff),
     (0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff,
      0xffffffffffff),
     (0x0, 0x4000000000000000, 0x0, 0x2000000000000000, 0x2000000000000000, 0x4000000000000000),
     (0x2800000000000000, 0x6800000000000000, 0x2000000000000000, 0x4000000000000000,
      0x4000000000000000, 0x6800000000000000),
     (0x3fffffffffffffff, 0x4000000000000001, 0x3fffffffffffffff, 0x4000000000000000,
      0x4000000000000000, 0x4000000000000001),
     (0x7ffffffffffffffe, 0x7fffffffffffffff, 0x7ffffffffffffffe, 0x7fffffffffffffff,
      0x7fffffffffffffff, 0x7fffffffffffffff),
     (0x7fffffffffffffff, 0x7fffffffffffffff, 0x7fffffffffffffff, 0x7fffffffffffffff,
      0x7fffffffffffffff, 0x7fffffffffffffff),
     (0x0, 0x8000000000000000, 0x0, 0x4000000000000000, 0x4000000000000000, 0x8000000000000000),
     (0x5000000000000000, 0xd000000000000000, 0x4000000000000000, 0x8000000000000000,
      0x8000000000000000, 0xd000000000000000),
     (0x7fffffffffffffff, 0x8000000000000001, 0x7fffffffffffffff, 0x8000000000000000,
      0x8000000000000000, 0x8000000000000001),
     (0xfffffffffffffffe, 0xffffffffffffffff, 0xfffffffffffffffe, 0xffffffffffffffff,
      0xffffffffffffffff, 0xffffffffffffffff),
     (0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
      0xffffffffffffffff, 0xffffffffffffffff)]
  for (s, e, ls, le, rs, re) in cover do
    let got := handle m (req "split_interval" [("lo", u64Json s), ("hi", u64Json e)])
    c.check (got == Json.mkObj [("op", "split_interval"), ("accept", true),
        ("left", subtreeJson ⟨ls, le⟩), ("right", subtreeJson ⟨rs, re⟩)]) fun _ =>
      s!"C.2.4 [{s}, {e}): {got.compress}"

/-! ### 6. Honest proofs, both hashes -/

def testRoundTrip (c : Ctx) (a : HashAlg) : IO Unit := do
  let m := Model.ofAlg a
  for n in List.range 41 do
    let D : List ByteArray := (List.range n).map fun i => s!"leaf {i}".toUTF8
    let root := mth m.H m.e D
    for i in List.range n do
      let leaf := m.H (.leaf D[i]!)
      c.check (accepted (handle m (classicInclReq (path m.H m.e i D) n root i leaf))) fun _ =>
        s!"round trip inclusion {i}/{n}"
      c.check (!accepted (handle m (classicInclReq (path m.H m.e i D) n (flipBit root) i leaf)))
        fun _ => s!"round trip inclusion {i}/{n}, flipped root"
    for k in List.range (n + 1) do
      let proof := subtreeProof m.H m.e 0 k D
      let mh := mth m.H m.e (D.take k)
      c.check (accepted (handle m (classicConsReq proof n root k mh))) fun _ =>
        s!"round trip consistency {k}/{n}"

end TlogOracle.SelfTest

open TlogOracle.SelfTest in
/-- Run every check. Returns the number of failures. -/
def runSelfTest (vectorsDir : String) : IO Nat := do
  let c ← Ctx.new
  let sections : List (String × IO Unit) :=
    [("SHA-2 FIPS 180-4 examples", testSha c),
     ("mth", testMth c),
     ("large subtree vectors", testLarge c vectorsDir),
     ("PLANTS-09 C.2.1, C.2.4", testC2 c),
     ("honest proofs, SHA-256", testRoundTrip c .sha256),
     ("honest proofs, SHA-384", testRoundTrip c .sha384),
     ("PLANTS-09 C.1 with SHA-256", testC1 c)]
  for (name, act) in sections do
    let t0 ← IO.monoMsNow
    let k0 ← c.failures.get
    let n0 ← c.checks.get
    act
    let t1 ← IO.monoMsNow
    let k1 ← c.failures.get
    let n1 ← c.checks.get
    IO.println s!"{name}: {n1 - n0} checks, {k1 - k0} failures ({t1 - t0} ms)"
  let k ← c.failures.get
  IO.println s!"total: {← c.checks.get} checks, {k} failures"
  return k
