/-!
# SHA-256 and SHA-384 (FIPS 180-4), in pure Lean

Used only by the executable oracle. Nothing in `Tlog` depends on it.

The initial hash values and the round constants are not typed in: FIPS 180-4
§4.2 and §5.3 define them as the first 32 (SHA-256) or 64 (SHA-384/512) bits of
the fractional parts of square and cube roots of the first primes, and they are
computed here from that definition with exact integer roots. The NIST example
vectors in `TlogOracle.SelfTest` check the result.
-/

namespace TlogOracle.Sha2

/-- `⌊n ^ (1/k)⌋`, by bitwise search from the top. -/
def iroot (k n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in List.range (n.log2 / k + 2) do
    let b := n.log2 / k + 1 - i
    let cand := r ||| (1 <<< b)
    if cand ^ k ≤ n then r := cand
  return r

/-- The first `count` primes. -/
def primes (count : Nat) : List Nat := Id.run do
  let mut ps : Array Nat := #[]
  let mut c := 2
  while ps.size < count do
    if ps.all (fun p => c % p != 0) then ps := ps.push c
    c := c + 1
  return ps.toList

/-- The first `bits` bits of the fractional part of `p ^ (1/k)`. -/
def fracRoot (k bits p : Nat) : Nat :=
  iroot k (p * 2 ^ (k * bits)) % 2 ^ bits

/-! ## SHA-256 -/

/-- FIPS 180-4 §4.2.2: `K₀ … K₆₃`. -/
def k256 : Array UInt32 :=
  ((primes 64).map fun p => UInt32.ofNat (fracRoot 3 32 p)).toArray

/-- FIPS 180-4 §5.3.3: the initial hash value. -/
def iv256 : Array UInt32 :=
  ((primes 8).map fun p => UInt32.ofNat (fracRoot 2 32 p)).toArray

@[inline] def rotr32 (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Pad a message to a multiple of `blockSize` bytes: `0x80`, zeros, then the
bit length in `lenBytes` big-endian bytes (FIPS 180-4 §5.1). -/
def pad (msg : ByteArray) (blockSize lenBytes : Nat) : ByteArray := Id.run do
  let mut m := msg.push 0x80
  while m.size % blockSize != blockSize - lenBytes do
    m := m.push 0
  let bitLen := msg.size * 8
  for i in List.range lenBytes do
    m := m.push (UInt8.ofNat ((bitLen >>> (8 * (lenBytes - 1 - i))) % 256))
  return m

def block256 (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for t in List.range 16 do
    let b := fun (j : Nat) => (m.get! (off + 4 * t + j)).toUInt32
    w := w.set! t ((b 0 <<< 24) ||| (b 1 <<< 16) ||| (b 2 <<< 8) ||| b 3)
  for t in List.range 48 do
    let t := t + 16
    let w15 := w[t - 15]!
    let w2 := w[t - 2]!
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := w.set! t (s1 + w[t - 7]! + s0 + w[t - 16]!)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for t in List.range 64 do
    let bs1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := hh + bs1 + ch + k256[t]! + w[t]!
    let bs0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := bs0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
    h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

def sha256 (msg : ByteArray) : ByteArray := Id.run do
  let m := pad msg 64 8
  let mut h := iv256
  for i in List.range (m.size / 64) do
    h := block256 h m (64 * i)
  let mut out := ByteArray.empty
  for x in h do
    for j in List.range 4 do
      out := out.push (UInt8.ofNat ((x >>> (UInt32.ofNat (24 - 8 * j))).toNat % 256))
  return out

/-! ## SHA-384 (SHA-512 compression, different IV, truncated) -/

/-- FIPS 180-4 §4.2.3: `K₀ … K₇₉`. -/
def k512 : Array UInt64 :=
  ((primes 80).map fun p => UInt64.ofNat (fracRoot 3 64 p)).toArray

/-- FIPS 180-4 §5.3.4: the SHA-384 initial hash value, from the 9th to 16th primes. -/
def iv384 : Array UInt64 :=
  (((primes 16).drop 8).map fun p => UInt64.ofNat (fracRoot 2 64 p)).toArray

@[inline] def rotr64 (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

def block512 (h : Array UInt64) (m : ByteArray) (off : Nat) : Array UInt64 := Id.run do
  let mut w : Array UInt64 := Array.replicate 80 0
  for t in List.range 16 do
    let mut x : UInt64 := 0
    for j in List.range 8 do
      x := (x <<< 8) ||| (m.get! (off + 8 * t + j)).toUInt64
    w := w.set! t x
  for t in List.range 64 do
    let t := t + 16
    let w15 := w[t - 15]!
    let w2 := w[t - 2]!
    let s0 := rotr64 w15 1 ^^^ rotr64 w15 8 ^^^ (w15 >>> 7)
    let s1 := rotr64 w2 19 ^^^ rotr64 w2 61 ^^^ (w2 >>> 6)
    w := w.set! t (s1 + w[t - 7]! + s0 + w[t - 16]!)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for t in List.range 80 do
    let bs1 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := hh + bs1 + ch + k512[t]! + w[t]!
    let bs0 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := bs0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
    h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

def sha384 (msg : ByteArray) : ByteArray := Id.run do
  let m := pad msg 128 16
  let mut h := iv384
  for i in List.range (m.size / 128) do
    h := block512 h m (128 * i)
  let mut out := ByteArray.empty
  for x in h.extract 0 6 do
    for j in List.range 8 do
      out := out.push (UInt8.ofNat ((x >>> (UInt64.ofNat (56 - 8 * j))).toNat % 256))
  return out

/-! ## Hex -/

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def toHex (b : ByteArray) : String :=
  b.foldl (fun s x => s.push (hexDigit (x.toNat / 16)) |>.push (hexDigit (x.toNat % 16))) ""

def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- Lowercase hex only (the protocol never produces or accepts uppercase). -/
def ofHex? (s : String) : Option ByteArray := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then none
  let mut out := ByteArray.empty
  for i in List.range (cs.size / 2) do
    let hi ← hexVal? cs[2 * i]!
    let lo ← hexVal? cs[2 * i + 1]!
    out := out.push (UInt8.ofNat (16 * hi + lo))
  return out

end TlogOracle.Sha2
