import Lean.Data.Json
import Tlog.Classic
import TlogOracle.Sha2

/-!
# The oracle's request handler

Instantiates the model (`Tlog.*`) with `α := ByteArray` and a real hash, and
maps JSON requests onto the model's definitions. The wire protocol is
documented in `TlogOracle.Main`.

Only model modules are imported (`Tlog.Classic`, which brings in `Tlog.MTH`,
`Tlog.Subtree`, `Tlog.Inclusion` and `Tlog.Consistency`). Nothing here is
instrumented: a rejection's `kind` is computed from the same step-1
predicates the model's own definitions test (`Valid`, index bounds, `hi ≤ n`).
-/

open Lean Tlog

namespace TlogOracle

inductive HashAlg where
  | sha256
  | sha384

def HashAlg.parse? : String → Option HashAlg
  | "sha256" => some .sha256
  | "sha384" => some .sha384
  | _ => none

def HashAlg.hash : HashAlg → ByteArray → ByteArray
  | .sha256 => Sha2.sha256
  | .sha384 => Sha2.sha384

/-- The model's parameters `H` and `e`, for a hash function `f`:
`H (leaf d) = f (0x00 ‖ d)`, `H (node l r) = f (0x01 ‖ l ‖ r)`, `e = f ""`. -/
structure Model where
  H : HashInput ByteArray → ByteArray
  e : ByteArray

def Model.ofHash (f : ByteArray → ByteArray) : Model where
  H
    | .leaf d => f (ByteArray.mk #[0x00] ++ d)
    | .node l r => f (ByteArray.mk #[0x01] ++ l ++ r)
  e := f ByteArray.empty

def Model.ofAlg (a : HashAlg) : Model := Model.ofHash a.hash

/-! ## Decoding -/

abbrev P := Except String

def field (j : Json) (k : String) : P Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing field '{k}'"

/-- A `u64` as a decimal string. -/
def u64Field (j : Json) (k : String) : P Nat := do
  let s ← (← field j k).getStr?
  unless !s.isEmpty && s.all Char.isDigit do
    throw s!"field '{k}': expected a decimal string"
  let v := s.toNat!
  if v ≥ 2 ^ 64 then throw s!"field '{k}': does not fit in u64"
  return v

def hexOf (k : String) (j : Json) : P ByteArray := do
  let s ← j.getStr?
  match Sha2.ofHex? s with
  | some b => pure b
  | none => throw s!"field '{k}': expected lowercase hex"

def hexField (j : Json) (k : String) : P ByteArray := do
  hexOf k (← field j k)

def hexListField (j : Json) (k : String) : P (List ByteArray) := do
  let arr ← (← field j k).getArr?
  arr.toList.mapM (hexOf k)

/-! ## Encoding -/

def u64Json (n : Nat) : Json := Json.str (toString n)

def hexJson (b : ByteArray) : Json := Json.str (Sha2.toHex b)

def subtreeJson (s : Subtree) : Json :=
  Json.mkObj [("lo", u64Json s.lo), ("hi", u64Json s.hi)]

def acceptF (extra : List (String × Json) := []) : List (String × Json) :=
  ("accept", Json.bool true) :: extra

/-- A rejection. `kind` is `"precondition"` (a step-1 check failed) or
`"proof"` (step 1 passed and the procedure rejected). `why` names the step-1
check that failed, or is `"proof"`. -/
def rejectF (kind why : String) : List (String × Json) :=
  [("accept", Json.bool false), ("kind", Json.str kind), ("why", Json.str why)]

def proofReject : List (String × Json) := rejectF "proof" "proof"

/-- The step-1 checks of PLANTS-09 §4.3.2: `Valid lo hi`, then `lo ≤ index < hi`.
`none` means they all hold. -/
def inclusionStep1 (lo hi index : Nat) : Option String :=
  if ¬ Valid lo hi then some "invalid_subtree"
  else if ¬ (lo ≤ index ∧ index < hi) then some "index_out_of_range"
  else none

/-- The step-1 checks of PLANTS-09 §4.4.3: `Valid lo hi`, then `hi ≤ n`. -/
def consistencyStep1 (n lo hi : Nat) : Option String :=
  if ¬ Valid lo hi then some "invalid_subtree"
  else if ¬ (hi ≤ n) then some "end_gt_n"
  else none

def verdict (ok : Bool) (step1 : Option String) : List (String × Json) :=
  if ok then acceptF
  else match step1 with
    | some why => rejectF "precondition" why
    | none => proofReject

/-! ## Operations -/

def dispatch (m : Model) (op : String) (j : Json) : P (List (String × Json)) := do
  match op with
  | "subtree_new" =>
    let lo ← u64Field j "lo"
    let hi ← u64Field j "hi"
    match subtreeNew lo hi with
    | some s => return acceptF [("lo", u64Json s.lo), ("hi", u64Json s.hi)]
    | none => return rejectF "precondition" "invalid_subtree"
  | "split_interval" =>
    let lo ← u64Field j "lo"
    let hi ← u64Field j "hi"
    match splitInterval lo hi with
    | some (l, r) => return acceptF [("left", subtreeJson l), ("right", subtreeJson r)]
    | none => return rejectF "precondition" "lo_gt_hi"
  | "mth" =>
    let leaves ← hexListField j "leaves"
    return [("hash", hexJson (mth m.H m.e leaves))]
  | "evaluate_subtree_inclusion_proof" =>
    let proof ← hexListField j "proof"
    let lo ← u64Field j "lo"
    let hi ← u64Field j "hi"
    let index ← u64Field j "index"
    let entry ← hexField j "entry_hash"
    match evaluateInclusion m.H proof lo hi index entry with
    | some r => return acceptF [("hash", hexJson r)]
    | none => return verdict false (inclusionStep1 lo hi index)
  | "verify_subtree_inclusion_proof" =>
    let proof ← hexListField j "proof"
    let lo ← u64Field j "lo"
    let hi ← u64Field j "hi"
    let index ← u64Field j "index"
    let entry ← hexField j "entry_hash"
    let sh ← hexField j "subtree_hash"
    return verdict (verifyInclusion m.H proof lo hi index entry sh) (inclusionStep1 lo hi index)
  | "verify_subtree_consistency_proof" =>
    let proof ← hexListField j "proof"
    let n ← u64Field j "n"
    let root ← hexField j "root_hash"
    let lo ← u64Field j "lo"
    let hi ← u64Field j "hi"
    let sh ← hexField j "subtree_hash"
    return verdict (verifyConsistency m.H m.e proof n root lo hi sh) (consistencyStep1 n lo hi)
  | "verify_inclusion_proof" =>
    let proof ← hexListField j "proof"
    let size ← u64Field j "tree_size"
    let root ← hexField j "root_hash"
    let idx ← u64Field j "leaf_index"
    let leaf ← hexField j "leaf_hash"
    return verdict (verifyInclusionProof m.H proof size root idx leaf)
      (inclusionStep1 0 size idx)
  | "verify_consistency_proof" =>
    let proof ← hexListField j "proof"
    let n ← u64Field j "n"
    let root ← hexField j "root_hash"
    let mm ← u64Field j "m"
    let mh ← hexField j "m_hash"
    return verdict (verifyConsistencyProof m.H m.e proof n root mm mh) (consistencyStep1 n 0 mm)
  | _ => throw s!"unknown op '{op}'"

/-- One request to one response. Never throws: a malformed request yields
`{"error": ...}`. The request's `id`, if any, is echoed. -/
def handle (m : Model) (j : Json) : Json :=
  let idF := match j.getObjVal? "id" with
    | .ok v => [("id", v)]
    | .error _ => []
  let r : P (String × List (String × Json)) := do
    let op ← (← field j "op").getStr?
    return (op, ← dispatch m op j)
  match r with
  | .ok (op, fs) => Json.mkObj (idF ++ [("op", Json.str op)] ++ fs)
  | .error msg => Json.mkObj (idF ++ [("error", Json.str msg)])

/-- One line to one line. -/
def handleLine (m : Model) (line : String) : String :=
  match Json.parse line with
  | .ok j => (handle m j).compress
  | .error msg => (Json.mkObj [("error", Json.str s!"bad JSON: {msg}")]).compress

end TlogOracle
