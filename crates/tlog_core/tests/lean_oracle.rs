// Copyright (c) 2025 Cloudflare, Inc. All rights reserved.
// SPDX-License-Identifier: BSD-3-Clause

//! Differential test of `tlog_core` against the Lean model's executable oracle.
//!
//! `proofs/tlog` models the subtree math of draft-ietf-plants-merkle-tree-certs-09
//! in Lean. `lake exe tlog-oracle --hash sha256|sha384` runs that model's own
//! definitions with the real hash, over a JSON-lines protocol (documented in
//! `proofs/tlog/TlogOracle/Main.lean`). This test streams randomly generated cases
//! through one oracle process and checks that the Rust agrees on every one.
//!
//! The test is `#[ignore]`d. To run it:
//!
//! ```text
//! (cd proofs/tlog && lake build tlog-oracle)
//! TLOG_LEAN_ORACLE=$PWD/proofs/tlog/.lake/build/bin/tlog-oracle \
//!     cargo test -p tlog_core --test lean_oracle -- --ignored --nocapture
//! ```
//!
//! `PROPTEST_CASES` sets the number of cases (default 10,000), and
//! `TLOG_LEAN_SEED` fixes the RNG seed (the seed in use is printed).
//! Without `TLOG_LEAN_ORACLE` the test prints a note and passes, so that
//! `cargo test -- --ignored` over the workspace stays usable.
//!
//! # What is compared
//!
//! * accept or reject;
//! * the evaluated hash (`evaluate_subtree_inclusion_proof`, `mth`);
//! * the returned subtrees (`Subtree::new`, `Subtree::split_interval`);
//! * the error class of a rejection. The oracle reports a coarse `kind` and a
//!   `why`. Rust has two relevant variants: `ConditionNotMet` (an invalid
//!   subtree, from `Subtree::new` and `Subtree::split_interval`) and
//!   `InvalidProof` (everything else). So `why` = `invalid_subtree` or `lo_gt_hi`
//!   must be `ConditionNotMet`, and `index_out_of_range`, `end_gt_n` and `proof`
//!   must be `InvalidProof`. Rust cannot tell those last three apart. Message
//!   text is never compared.
//!
//! # Known divergence D1
//!
//! With an empty subtree (`start == end`), `n == 0`, an empty proof and subtree
//! hash `HASH()`, Rust additionally requires `root_hash == HASH()`. The model
//! (literal -09 section 4.4.3 step 2) accepts any root. That exact pattern is
//! expected, and counted; any other mismatch fails the test.
//!
//! Failures print the shrunk case as one JSON line in the oracle's request format:
//! `echo '<line>' | lake exe tlog-oracle --hash sha256`.

use std::{
    cell::RefCell,
    collections::BTreeMap,
    fmt::Write as _,
    io::{BufRead, BufReader, Write},
    panic::{AssertUnwindSafe, catch_unwind},
    path::PathBuf,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::OnceLock,
    time::{Instant, SystemTime, UNIX_EPOCH},
};

use proptest::{
    prelude::*,
    test_runner::{Config, RngAlgorithm, TestCaseError, TestError, TestRng, TestRunner},
};
use serde_json::{Value, json};
use tlog_core::{
    EMPTY_HASH, HASH_SIZE, Hash, HashReader, Proof, Subtree, TlogError, consistency_proof,
    evaluate_subtree_inclusion_proof, inclusion_proof, record_hash, subtree_consistency_proof,
    subtree_hash, subtree_inclusion_proof, tree_hash, verify_consistency_proof,
    verify_inclusion_proof, verify_subtree_consistency_proof, verify_subtree_inclusion_proof,
};

const DEFAULT_CASES: u32 = 10_000;

/// The shared tree has this many leaves, plus a few spare.
const MAX_LEAVES: u64 = 4_100;

// ---------------------------------------------------------------------------
// Hex, hashes, the shared tree
// ---------------------------------------------------------------------------

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}

fn hash_hex(h: &Hash) -> String {
    hex(&h.0)
}

/// A deterministic hash for a seed, of exactly `HASH_SIZE` bytes.
fn seed_hash(seed: u64) -> Hash {
    record_hash(&seed.to_le_bytes())
}

fn flip_bit(h: &mut Hash, bit: usize) {
    h.0[(bit / 8) % HASH_SIZE] ^= 1 << (bit % 8);
}

fn to_usize(v: u64) -> usize {
    usize::try_from(v).unwrap()
}

/// In-memory stored hashes (post-order), as in the unit tests of `lib.rs`.
struct Store(Vec<Hash>);

impl HashReader for Store {
    fn read_hashes(&self, indexes: &[u64]) -> Result<Vec<Hash>, TlogError> {
        indexes
            .iter()
            .map(|&i| {
                usize::try_from(i)
                    .ok()
                    .and_then(|i| self.0.get(i).copied())
                    .ok_or(TlogError::BadMath)
            })
            .collect()
    }
}

struct Tree {
    store: Store,
    leaf_data: Vec<Vec<u8>>,
    leaf_hashes: Vec<Hash>,
}

/// One tree for all cases. Storage for a smaller tree is a prefix of this one.
fn tree() -> &'static Tree {
    static TREE: OnceLock<Tree> = OnceLock::new();
    TREE.get_or_init(|| {
        let mut store = Store(Vec::new());
        let mut leaf_data = Vec::new();
        let mut leaf_hashes = Vec::new();
        for i in 0..MAX_LEAVES + 8 {
            let data = format!("leaf {i}").into_bytes();
            leaf_hashes.push(record_hash(&data));
            let hashes = tlog_core::stored_hashes(i, &data, &store).unwrap();
            store.0.extend(hashes);
            leaf_data.push(data);
        }
        Tree {
            store,
            leaf_data,
            leaf_hashes,
        }
    })
}

// ---------------------------------------------------------------------------
// The oracle process
// ---------------------------------------------------------------------------

struct Oracle {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
}

impl Oracle {
    fn spawn(path: &PathBuf) -> Self {
        let hash = if cfg!(feature = "sha384") {
            "sha384"
        } else {
            "sha256"
        };
        let mut child = Command::new(path)
            .args(["--hash", hash])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot start the Lean oracle at {}: {e}", path.display()));
        let stdin = child.stdin.take();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Oracle {
            child,
            stdin,
            stdout,
            next_id: 0,
        }
    }

    /// Send one request, read one response. The request's `id` is set here and
    /// must come back unchanged.
    fn ask(&mut self, mut request: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        request["id"] = json!(id);
        let line = request.to_string();
        let stdin = self.stdin.as_mut().unwrap();
        writeln!(stdin, "{line}")
            .and_then(|()| stdin.flush())
            .unwrap_or_else(|e| panic!("oracle stdin closed ({e}) at request {line}"));
        let mut out = String::new();
        let n = self.stdout.read_line(&mut out).unwrap();
        assert!(n > 0, "oracle closed stdout at request {line}");
        let response: Value = serde_json::from_str(out.trim())
            .unwrap_or_else(|e| panic!("oracle sent invalid JSON ({e}): {out}"));
        assert_eq!(
            response["id"],
            json!(id),
            "oracle response out of step: {response} for {line}"
        );
        response
    }
}

impl Drop for Oracle {
    fn drop(&mut self) {
        drop(self.stdin.take());
        let _ = self.child.wait();
    }
}

fn oracle_path() -> Option<PathBuf> {
    let path = PathBuf::from(std::env::var_os("TLOG_LEAN_ORACLE")?);
    if path.is_relative() {
        // Cargo runs integration tests from the crate directory.
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        return Some(root.join(path));
    }
    Some(path)
}

// ---------------------------------------------------------------------------
// Cases
// ---------------------------------------------------------------------------

/// One request to the oracle, with every input fully materialized.
#[derive(Clone, Debug)]
enum Case {
    SubtreeNew {
        lo: u64,
        hi: u64,
    },
    SplitInterval {
        lo: u64,
        hi: u64,
    },
    /// The hash of leaves `lo..hi` of the shared tree. With `via_tree` (only
    /// when `lo == 0`) the Rust side uses `tree_hash(hi)` instead.
    Mth {
        lo: u64,
        hi: u64,
        via_tree: bool,
    },
    Eval {
        proof: Proof,
        lo: u64,
        hi: u64,
        index: u64,
        entry: Hash,
    },
    Incl {
        proof: Proof,
        lo: u64,
        hi: u64,
        index: u64,
        entry: Hash,
        subtree: Hash,
    },
    SubCons {
        proof: Proof,
        n: u64,
        root: Hash,
        lo: u64,
        hi: u64,
        subtree: Hash,
    },
    ClassicIncl {
        proof: Proof,
        tree_size: u64,
        root: Hash,
        leaf_index: u64,
        leaf: Hash,
    },
    ClassicCons {
        proof: Proof,
        n: u64,
        root: Hash,
        m: u64,
        m_hash: Hash,
    },
    /// A Rust proof generator failed on honest input. Always a failure.
    GenFailure(String),
}

const OPS: [&str; 8] = [
    "subtree_new",
    "split_interval",
    "mth",
    "evaluate_subtree_inclusion_proof",
    "verify_subtree_inclusion_proof",
    "verify_subtree_consistency_proof",
    "verify_inclusion_proof",
    "verify_consistency_proof",
];

fn hex_list(proof: &[Hash]) -> Vec<String> {
    proof.iter().map(hash_hex).collect()
}

impl Case {
    fn op(&self) -> &'static str {
        match self {
            Case::SubtreeNew { .. } => OPS[0],
            Case::SplitInterval { .. } => OPS[1],
            Case::Mth { .. } => OPS[2],
            Case::Eval { .. } => OPS[3],
            Case::Incl { .. } => OPS[4],
            Case::SubCons { .. } => OPS[5],
            Case::ClassicIncl { .. } => OPS[6],
            Case::ClassicCons { .. } => OPS[7],
            Case::GenFailure(_) => "generator_failure",
        }
    }

    /// The oracle request, without `id`.
    fn request(&self) -> Value {
        let op = self.op();
        match self {
            Case::SubtreeNew { lo, hi } | Case::SplitInterval { lo, hi } => {
                json!({"op": op, "lo": lo.to_string(), "hi": hi.to_string()})
            }
            Case::Mth { lo, hi, .. } => {
                let leaves: Vec<String> = (to_usize(*lo)..to_usize(*hi))
                    .map(|i| hex(&tree().leaf_data[i]))
                    .collect();
                json!({"op": op, "leaves": leaves})
            }
            Case::Eval {
                proof,
                lo,
                hi,
                index,
                entry,
            } => json!({
                "op": op, "proof": hex_list(proof), "lo": lo.to_string(),
                "hi": hi.to_string(), "index": index.to_string(),
                "entry_hash": hash_hex(entry),
            }),
            Case::Incl {
                proof,
                lo,
                hi,
                index,
                entry,
                subtree,
            } => json!({
                "op": op, "proof": hex_list(proof), "lo": lo.to_string(),
                "hi": hi.to_string(), "index": index.to_string(),
                "entry_hash": hash_hex(entry), "subtree_hash": hash_hex(subtree),
            }),
            Case::SubCons {
                proof,
                n,
                root,
                lo,
                hi,
                subtree,
            } => json!({
                "op": op, "proof": hex_list(proof), "n": n.to_string(),
                "root_hash": hash_hex(root), "lo": lo.to_string(),
                "hi": hi.to_string(), "subtree_hash": hash_hex(subtree),
            }),
            Case::ClassicIncl {
                proof,
                tree_size,
                root,
                leaf_index,
                leaf,
            } => json!({
                "op": op, "proof": hex_list(proof), "tree_size": tree_size.to_string(),
                "root_hash": hash_hex(root), "leaf_index": leaf_index.to_string(),
                "leaf_hash": hash_hex(leaf),
            }),
            Case::ClassicCons {
                proof,
                n,
                root,
                m,
                m_hash,
            } => json!({
                "op": op, "proof": hex_list(proof), "n": n.to_string(),
                "root_hash": hash_hex(root), "m": m.to_string(),
                "m_hash": hash_hex(m_hash),
            }),
            Case::GenFailure(_) => Value::Null,
        }
    }

    /// The D1 pattern, exactly: an empty subtree, `n == 0`, an empty proof, subtree
    /// hash `HASH()`, and a root that is not `HASH()`.
    fn is_d1_pattern(&self) -> bool {
        match self {
            Case::SubCons {
                proof,
                n,
                root,
                lo,
                hi,
                subtree,
            } => {
                *n == 0
                    && lo == hi
                    && proof.is_empty()
                    && *subtree == EMPTY_HASH
                    && *root != EMPTY_HASH
            }
            Case::ClassicCons {
                proof,
                n,
                root,
                m,
                m_hash,
            } => {
                *n == 0
                    && *m == 0
                    && proof.is_empty()
                    && *m_hash == EMPTY_HASH
                    && *root != EMPTY_HASH
            }
            _ => false,
        }
    }
}

// ---------------------------------------------------------------------------
// The Rust side
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq)]
enum ErrClass {
    /// `TlogError::ConditionNotMet`
    ConditionNotMet,
    /// `TlogError::InvalidProof`
    InvalidProof,
    /// Any other variant, or a panic.
    Other(String),
}

impl From<TlogError> for ErrClass {
    fn from(e: TlogError) -> Self {
        match e {
            TlogError::ConditionNotMet(_) => ErrClass::ConditionNotMet,
            TlogError::InvalidProof => ErrClass::InvalidProof,
            other => ErrClass::Other(format!("{other:?}")),
        }
    }
}

#[derive(Debug)]
enum RustResult {
    Accept,
    Hash(Hash),
    Subtree(u64, u64),
    Subtrees((u64, u64), (u64, u64)),
    Err(ErrClass),
}

fn unit(r: Result<(), TlogError>) -> RustResult {
    match r {
        Ok(()) => RustResult::Accept,
        Err(e) => RustResult::Err(e.into()),
    }
}

fn run_rust(case: &Case) -> RustResult {
    let t = tree();
    match case {
        Case::SubtreeNew { lo, hi } => match Subtree::new(*lo, *hi) {
            Ok(s) => RustResult::Subtree(s.lo(), s.hi()),
            Err(e) => RustResult::Err(e.into()),
        },
        Case::SplitInterval { lo, hi } => match Subtree::split_interval(*lo, *hi) {
            Ok((l, r)) => RustResult::Subtrees((l.lo(), l.hi()), (r.lo(), r.hi())),
            Err(e) => RustResult::Err(e.into()),
        },
        Case::Mth { lo, hi, via_tree } => {
            let h = if *via_tree {
                tree_hash(*hi, &t.store)
            } else {
                Subtree::new(*lo, *hi).and_then(|s| subtree_hash(&s, &t.store))
            };
            match h {
                Ok(h) => RustResult::Hash(h),
                Err(e) => RustResult::Err(e.into()),
            }
        }
        Case::Eval {
            proof,
            lo,
            hi,
            index,
            entry,
        } => match Subtree::new(*lo, *hi) {
            Err(e) => RustResult::Err(e.into()),
            Ok(s) => match evaluate_subtree_inclusion_proof(proof, &s, *index, *entry) {
                Ok(h) => RustResult::Hash(h),
                Err(e) => RustResult::Err(e.into()),
            },
        },
        Case::Incl {
            proof,
            lo,
            hi,
            index,
            entry,
            subtree,
        } => match Subtree::new(*lo, *hi) {
            Err(e) => RustResult::Err(e.into()),
            Ok(s) => unit(verify_subtree_inclusion_proof(
                proof, &s, *subtree, *index, *entry,
            )),
        },
        Case::SubCons {
            proof,
            n,
            root,
            lo,
            hi,
            subtree,
        } => match Subtree::new(*lo, *hi) {
            Err(e) => RustResult::Err(e.into()),
            Ok(s) => unit(verify_subtree_consistency_proof(
                proof, *n, *root, &s, *subtree,
            )),
        },
        Case::ClassicIncl {
            proof,
            tree_size,
            root,
            leaf_index,
            leaf,
        } => unit(verify_inclusion_proof(
            proof,
            *tree_size,
            *root,
            *leaf_index,
            *leaf,
        )),
        Case::ClassicCons {
            proof,
            n,
            root,
            m,
            m_hash,
        } => unit(verify_consistency_proof(proof, *n, *root, *m, *m_hash)),
        Case::GenFailure(_) => unreachable!("generator failures are reported before this"),
    }
}

/// Run the Rust side, turning a panic into a reportable result.
fn run_rust_catching(case: &Case) -> RustResult {
    catch_unwind(AssertUnwindSafe(|| run_rust(case))).unwrap_or_else(|payload| {
        let msg = payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(ToString::to_string))
            .unwrap_or_default();
        RustResult::Err(ErrClass::Other(format!("panic: {msg}")))
    })
}

// ---------------------------------------------------------------------------
// Comparison
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tag {
    Accept,
    Precondition,
    Proof,
    /// The known divergence D1.
    D1,
}

fn oracle_subtree(v: &Value) -> Option<(u64, u64)> {
    Some((
        v["lo"].as_str()?.parse().ok()?,
        v["hi"].as_str()?.parse().ok()?,
    ))
}

/// Compare one case. `Err` describes a mismatch.
fn compare(case: &Case, oracle: &Value, rust: &RustResult) -> Result<Tag, String> {
    if let Some(e) = oracle.get("error") {
        return Err(format!("the oracle rejected the request as malformed: {e}"));
    }
    // `mth` has no verdict: it always returns a hash.
    if let Case::Mth { .. } = case {
        let RustResult::Hash(h) = rust else {
            return Err("Rust failed to hash a valid subtree".into());
        };
        return if oracle["hash"].as_str() == Some(&hash_hex(h)) {
            Ok(Tag::Accept)
        } else {
            Err("mth hashes differ".into())
        };
    }
    let oracle_accepts = oracle["accept"]
        .as_bool()
        .ok_or("oracle response has no `accept`")?;
    match (oracle_accepts, rust) {
        (true, RustResult::Err(ErrClass::InvalidProof)) if case.is_d1_pattern() => Ok(Tag::D1),
        (true, RustResult::Err(class)) => {
            Err(format!("oracle accepts, Rust rejects with {class:?}"))
        }
        (false, RustResult::Err(class)) => compare_rejection(oracle, class),
        (false, _) => Err("oracle rejects, Rust accepts".into()),
        (true, accepted) => compare_acceptance(oracle, accepted).map(|()| Tag::Accept),
    }
}

fn compare_rejection(oracle: &Value, class: &ErrClass) -> Result<Tag, String> {
    let kind = oracle["kind"].as_str().unwrap_or("?");
    let why = oracle["why"].as_str().unwrap_or("?");
    // `kind` is "precondition" exactly when a step-1 check failed.
    if (kind == "precondition") == (why == "proof") {
        return Err(format!("oracle reports inconsistent kind {kind}/{why}"));
    }
    let expected = match why {
        "invalid_subtree" | "lo_gt_hi" => ErrClass::ConditionNotMet,
        "index_out_of_range" | "end_gt_n" | "proof" => ErrClass::InvalidProof,
        other => return Err(format!("oracle reports unknown reason {other}")),
    };
    if *class != expected {
        return Err(format!(
            "error class: oracle says {kind}/{why} (expects {expected:?}), Rust returned {class:?}"
        ));
    }
    Ok(if kind == "precondition" {
        Tag::Precondition
    } else {
        Tag::Proof
    })
}

fn compare_acceptance(oracle: &Value, rust: &RustResult) -> Result<(), String> {
    match rust {
        RustResult::Accept => Ok(()),
        RustResult::Hash(h) => {
            if oracle["hash"].as_str() == Some(&hash_hex(h)) {
                Ok(())
            } else {
                Err(format!("evaluated hashes differ: Rust {}", hash_hex(h)))
            }
        }
        RustResult::Subtree(lo, hi) => {
            if oracle_subtree(oracle) == Some((*lo, *hi)) {
                Ok(())
            } else {
                Err("subtrees differ".into())
            }
        }
        RustResult::Subtrees(l, r) => {
            if oracle_subtree(&oracle["left"]) == Some(*l)
                && oracle_subtree(&oracle["right"]) == Some(*r)
            {
                Ok(())
            } else {
                Err("split subtrees differ".into())
            }
        }
        RustResult::Err(_) => unreachable!(),
    }
}

// ---------------------------------------------------------------------------
// Strategies: arithmetic
// ---------------------------------------------------------------------------

/// `0, 1, 2, 3, 2^k - 1, 2^k, 2^k + 1` for every `k`, and `u64::MAX - 1`, `u64::MAX`.
fn edge_values() -> Vec<u64> {
    let mut v = vec![0, 1, 2, 3, u64::MAX - 1, u64::MAX];
    for k in 1..64 {
        let p = 1_u64 << k;
        v.extend([p - 1, p, p + 1]);
    }
    v
}

fn edge_u64() -> BoxedStrategy<u64> {
    prop_oneof![
        5 => prop::sample::select(edge_values()),
        2 => (0_u32..64, -3_i64..=3).prop_map(|(k, d)| (1_u64 << k).wrapping_add_signed(d)),
        2 => any::<u64>(),
        1 => 0_u64..300,
    ]
    .boxed()
}

/// A `(lo, hi)` pair for `Subtree::new` and `Subtree::split_interval`.
fn arith_pair() -> BoxedStrategy<(u64, u64)> {
    let valid = (0_u32..64, 0_u64..8, any::<u64>(), 0_u8..6).prop_map(|(k, off, j, perturb)| {
        let align = 1_u64 << k;
        let size = align - off % (align / 2).max(1);
        let mut lo = j & !(align - 1);
        if lo.checked_add(size).is_none() {
            lo = 0;
        }
        let mut hi = lo + size;
        match perturb {
            1 => hi = hi.wrapping_add(1),
            2 => hi = hi.wrapping_sub(1),
            3 => lo = lo.wrapping_add(1),
            4 => lo = lo.wrapping_sub(1),
            _ => {}
        }
        (lo, hi)
    });
    let huge = (0_u64..3, 0_u64..4, any::<bool>()).prop_map(|(lo, d, up)| {
        if up {
            (lo, (1_u64 << 63) + d)
        } else {
            (lo, u64::MAX - d)
        }
    });
    prop_oneof![
        3 => (edge_u64(), edge_u64()),
        3 => (edge_u64(), edge_u64()).prop_map(|(lo, size)| (lo, lo.saturating_add(size))),
        4 => valid,
        1 => huge,
        1 => (0_u64..70, 0_u64..70),
    ]
    .boxed()
}

// ---------------------------------------------------------------------------
// Strategies: trees, subtrees and mutations
// ---------------------------------------------------------------------------

fn near_pow2() -> impl Strategy<Value = u64> {
    (0_u32..=12, -2_i64..=2)
        .prop_map(|(k, d)| (1_u64 << k).saturating_add_signed(d).min(MAX_LEAVES))
}

/// Tree sizes, concentrated at and around powers of two, with `n = 0` included.
fn tree_size() -> BoxedStrategy<u64> {
    prop_oneof![
        1 => Just(0_u64),
        5 => near_pow2(),
        3 => 0..=MAX_LEAVES,
        2 => 0_u64..=40,
    ]
    .boxed()
}

#[derive(Clone, Debug)]
enum SizeSel {
    Zero,
    Full,
    Val(u64),
}

#[derive(Clone, Debug)]
enum PosSel {
    First,
    Last,
    Any(u64),
}

/// A valid subtree `[lo, hi)` of a tree of `n` leaves, chosen by construction.
#[derive(Clone, Debug)]
struct SubSel {
    n: u64,
    size: SizeSel,
    pos: PosSel,
}

impl SubSel {
    /// `(n, lo, hi)`, with `hi <= n` and `lo` a multiple of `BIT_CEIL(hi - lo)`.
    fn resolve(&self) -> (u64, u64, u64) {
        let n = self.n;
        let size = match self.size {
            SizeSel::Zero => 0,
            SizeSel::Full => n,
            SizeSel::Val(v) => v.min(n),
        };
        let align = size.next_power_of_two();
        let max_slot = (n - size) / align;
        let slot = match self.pos {
            PosSel::First => 0,
            PosSel::Last => max_slot,
            PosSel::Any(x) => x % (max_slot + 1),
        };
        let lo = slot * align;
        (n, lo, lo + size)
    }
}

fn sub_sel() -> BoxedStrategy<SubSel> {
    let size = prop_oneof![
        1 => Just(SizeSel::Zero),
        3 => Just(SizeSel::Full),
        4 => near_pow2().prop_map(SizeSel::Val),
        3 => (0..=MAX_LEAVES).prop_map(SizeSel::Val),
        2 => (0_u64..=12).prop_map(SizeSel::Val),
    ];
    let pos = prop_oneof![
        2 => Just(PosSel::First),
        2 => Just(PosSel::Last),
        3 => any::<u64>().prop_map(PosSel::Any),
    ];
    (tree_size(), size, pos)
        .prop_map(|(n, size, pos)| SubSel { n, size, pos })
        .boxed()
}

/// Which leaf of `[lo, hi)`.
#[derive(Clone, Debug)]
enum IdxSel {
    First,
    Last,
    Any(u64),
}

fn idx_sel() -> BoxedStrategy<IdxSel> {
    prop_oneof![
        2 => Just(IdxSel::First),
        2 => Just(IdxSel::Last),
        4 => any::<u64>().prop_map(IdxSel::Any),
    ]
    .boxed()
}

impl IdxSel {
    fn resolve(&self, lo: u64, hi: u64) -> u64 {
        let size = hi - lo;
        if size == 0 {
            return lo;
        }
        lo + match self {
            IdxSel::First => 0,
            IdxSel::Last => size - 1,
            IdxSel::Any(x) => x % size,
        }
    }
}

#[derive(Clone, Debug)]
enum ProofMut {
    Flip { elem: usize, bit: usize },
    Drop(usize),
    Append(u64),
    Prepend(u64),
    Duplicate(usize),
    Swap(usize, usize),
    Replace(usize, u64),
}

impl ProofMut {
    fn apply(&self, proof: &mut Proof) {
        let len = proof.len();
        match *self {
            ProofMut::Flip { elem, bit } if len > 0 => flip_bit(&mut proof[elem % len], bit),
            ProofMut::Drop(i) if len > 0 => {
                proof.remove(i % len);
            }
            ProofMut::Append(seed) => proof.push(seed_hash(seed)),
            ProofMut::Prepend(seed) => proof.insert(0, seed_hash(seed)),
            ProofMut::Duplicate(i) if len > 0 => {
                let h = proof[i % len];
                proof.insert(i % len, h);
            }
            ProofMut::Swap(i, j) if len > 1 => proof.swap(i % len, j % len),
            ProofMut::Replace(i, seed) if len > 0 => proof[i % len] = seed_hash(seed),
            _ => {}
        }
    }
}

fn proof_mut() -> BoxedStrategy<ProofMut> {
    let ix = 0_usize..16;
    prop_oneof![
        3 => (ix.clone(), 0_usize..(HASH_SIZE * 8)).prop_map(|(elem, bit)| ProofMut::Flip { elem, bit }),
        3 => ix.clone().prop_map(ProofMut::Drop),
        2 => any::<u64>().prop_map(ProofMut::Append),
        1 => any::<u64>().prop_map(ProofMut::Prepend),
        2 => ix.clone().prop_map(ProofMut::Duplicate),
        2 => (ix.clone(), ix.clone()).prop_map(|(i, j)| ProofMut::Swap(i, j)),
        1 => (ix, any::<u64>()).prop_map(|(i, s)| ProofMut::Replace(i, s)),
    ]
    .boxed()
}

#[derive(Clone, Debug)]
enum Tweak {
    Keep,
    Add(i64),
    Set(u64),
}

impl Tweak {
    fn apply(&self, v: u64) -> u64 {
        match *self {
            Tweak::Keep => v,
            Tweak::Add(d) => v.wrapping_add_signed(d),
            Tweak::Set(x) => x,
        }
    }
}

fn tweak() -> BoxedStrategy<Tweak> {
    prop_oneof![
        3 => Just(Tweak::Keep),
        5 => (-3_i64..=3).prop_map(Tweak::Add),
        2 => edge_u64().prop_map(Tweak::Set),
    ]
    .boxed()
}

#[derive(Clone, Debug)]
enum HashTweak {
    Keep,
    Flip(usize),
    Random(u64),
    Empty,
}

impl HashTweak {
    fn apply(&self, mut h: Hash) -> Hash {
        match *self {
            HashTweak::Keep => {}
            HashTweak::Flip(bit) => flip_bit(&mut h, bit),
            HashTweak::Random(seed) => h = seed_hash(seed),
            HashTweak::Empty => h = EMPTY_HASH,
        }
        h
    }
}

fn hash_tweak() -> BoxedStrategy<HashTweak> {
    prop_oneof![
        3 => Just(HashTweak::Keep),
        3 => (0_usize..(HASH_SIZE * 8)).prop_map(HashTweak::Flip),
        1 => any::<u64>().prop_map(HashTweak::Random),
        2 => Just(HashTweak::Empty),
    ]
    .boxed()
}

/// Everything that can be changed in an honest case.
#[derive(Clone, Debug)]
struct Mutation {
    proof: Vec<ProofMut>,
    /// Replace the whole proof with these random hashes.
    garbage: Option<Vec<u64>>,
    scalars: [Tweak; 3],
    hashes: [HashTweak; 2],
}

impl Mutation {
    fn none() -> Self {
        Mutation {
            proof: vec![],
            garbage: None,
            scalars: [Tweak::Keep, Tweak::Keep, Tweak::Keep],
            hashes: [HashTweak::Keep, HashTweak::Keep],
        }
    }

    /// Whether this leaves the honest case unchanged.
    fn is_noop(&self) -> bool {
        self.proof.is_empty()
            && self.garbage.is_none()
            && self.scalars.iter().all(|t| matches!(t, Tweak::Keep))
            && self.hashes.iter().all(|t| matches!(t, HashTweak::Keep))
    }

    fn apply_proof(&self, proof: &mut Proof) {
        if let Some(seeds) = &self.garbage {
            *proof = seeds.iter().copied().map(seed_hash).collect();
        }
        for m in &self.proof {
            m.apply(proof);
        }
    }
}

fn mutation() -> BoxedStrategy<Mutation> {
    let proof_only = prop::collection::vec(proof_mut(), 1..=2).prop_map(|proof| Mutation {
        proof,
        ..Mutation::none()
    });
    let one_scalar = (0_usize..3, tweak()).prop_map(|(i, t)| {
        let mut m = Mutation::none();
        m.scalars[i] = t;
        m
    });
    let one_hash = (0_usize..2, hash_tweak()).prop_map(|(i, t)| {
        let mut m = Mutation::none();
        m.hashes[i] = t;
        m
    });
    let combo = (
        prop::collection::vec(proof_mut(), 0..=2),
        [tweak(), tweak(), tweak()],
        [hash_tweak(), hash_tweak()],
    )
        .prop_map(|(proof, scalars, hashes)| Mutation {
            proof,
            garbage: None,
            scalars,
            hashes,
        });
    let garbage = prop::collection::vec(any::<u64>(), 0..=8).prop_map(|seeds| Mutation {
        garbage: Some(seeds),
        ..Mutation::none()
    });
    prop_oneof![
        3 => Just(Mutation::none()),
        6 => proof_only,
        4 => one_scalar,
        2 => one_hash,
        3 => combo,
        1 => garbage,
    ]
    .boxed()
}

// ---------------------------------------------------------------------------
// Strategies: cases
// ---------------------------------------------------------------------------

fn gen_failure(what: &str, e: &TlogError) -> Case {
    Case::GenFailure(format!("{what} failed on honest input: {e:?}"))
}

fn incl_case(sel: &SubSel, idx: &IdxSel, mu: &Mutation, eval: bool) -> Case {
    let t = tree();
    let (_, lo, hi) = sel.resolve();
    let index = idx.resolve(lo, hi);
    let entry = t.leaf_hashes[to_usize(index)];
    let (mut proof, subtree) = if lo == hi {
        (vec![], EMPTY_HASH)
    } else {
        let s = Subtree::new(lo, hi).unwrap();
        match (
            subtree_inclusion_proof(&s, index, &t.store),
            subtree_hash(&s, &t.store),
        ) {
            (Ok(p), Ok(h)) => (p, h),
            (Err(e), _) | (_, Err(e)) => return gen_failure("subtree_inclusion_proof", &e),
        }
    };
    mu.apply_proof(&mut proof);
    let [lo, hi, index] = [
        mu.scalars[0].apply(lo),
        mu.scalars[1].apply(hi),
        mu.scalars[2].apply(index),
    ];
    let entry = mu.hashes[0].apply(entry);
    if eval {
        Case::Eval {
            proof,
            lo,
            hi,
            index,
            entry,
        }
    } else {
        Case::Incl {
            proof,
            lo,
            hi,
            index,
            entry,
            subtree: mu.hashes[1].apply(subtree),
        }
    }
}

fn sub_cons_case(sel: &SubSel, mu: &Mutation) -> Case {
    let store = &tree().store;
    let (n, lo, hi) = sel.resolve();
    let sub = Subtree::new(lo, hi).unwrap();
    let (mut proof, root, subtree) = match (
        subtree_consistency_proof(n, &sub, store),
        tree_hash(n, store),
        subtree_hash(&sub, store),
    ) {
        (Ok(proof), Ok(root), Ok(hash)) => (proof, root, hash),
        (Err(e), _, _) | (_, Err(e), _) | (_, _, Err(e)) => {
            return gen_failure("subtree_consistency_proof", &e);
        }
    };
    mu.apply_proof(&mut proof);
    Case::SubCons {
        proof,
        n: mu.scalars[0].apply(n),
        root: mu.hashes[0].apply(root),
        lo: mu.scalars[1].apply(lo),
        hi: mu.scalars[2].apply(hi),
        subtree: mu.hashes[1].apply(subtree),
    }
}

fn classic_incl_case(sel: &SubSel, idx: &IdxSel, mu: &Mutation) -> Case {
    let store = &tree().store;
    let n = sel.n;
    let index = idx.resolve(0, n);
    // An empty tree has no leaf to prove, so there is no honest proof at `n == 0`.
    let (mut proof, root) = if n == 0 {
        (vec![], EMPTY_HASH)
    } else {
        match (inclusion_proof(n, index, store), tree_hash(n, store)) {
            (Ok(proof), Ok(root)) => (proof, root),
            (Err(e), _) | (_, Err(e)) => return gen_failure("inclusion_proof", &e),
        }
    };
    mu.apply_proof(&mut proof);
    Case::ClassicIncl {
        proof,
        tree_size: mu.scalars[0].apply(n),
        root: mu.hashes[0].apply(root),
        leaf_index: mu.scalars[1].apply(index),
        leaf: mu.hashes[1].apply(tree().leaf_hashes[to_usize(index)]),
    }
}

fn classic_cons_case(sel: &SubSel, mu: &Mutation) -> Case {
    let store = &tree().store;
    // `m <= n`, with `m` picked by the subtree selector's size.
    let (n, _, m) = SubSel {
        pos: PosSel::First,
        ..sel.clone()
    }
    .resolve();
    let (mut proof, root, m_hash) = match (
        consistency_proof(n, m, store),
        tree_hash(n, store),
        tree_hash(m, store),
    ) {
        (Ok(proof), Ok(root), Ok(hash)) => (proof, root, hash),
        (Err(e), _, _) | (_, Err(e), _) | (_, _, Err(e)) => {
            return gen_failure("consistency_proof", &e);
        }
    };
    mu.apply_proof(&mut proof);
    Case::ClassicCons {
        proof,
        n: mu.scalars[0].apply(n),
        root: mu.hashes[0].apply(root),
        m: mu.scalars[1].apply(m),
        m_hash: mu.hashes[1].apply(m_hash),
    }
}

fn random_proof() -> impl Strategy<Value = Proof> {
    prop::collection::vec(any::<u64>().prop_map(seed_hash), 0..=8)
}

/// Unstructured cases: random proofs, hashes and edge-weighted scalars.
fn garbage_case() -> BoxedStrategy<Case> {
    let scalar = prop_oneof![3 => edge_u64(), 3 => 0_u64..70];
    let h = || prop_oneof![3 => any::<u64>().prop_map(seed_hash), 1 => Just(EMPTY_HASH)];
    let s = || scalar.clone();
    prop_oneof![
        (random_proof(), s(), s(), s(), h()).prop_map(|(proof, lo, hi, index, entry)| Case::Eval {
            proof,
            lo,
            hi,
            index,
            entry
        }),
        (random_proof(), s(), s(), s(), h(), h()).prop_map(
            |(proof, lo, hi, index, entry, subtree)| Case::Incl {
                proof,
                lo,
                hi,
                index,
                entry,
                subtree
            }
        ),
        (random_proof(), s(), h(), s(), s(), h()).prop_map(|(proof, n, root, lo, hi, subtree)| {
            Case::SubCons {
                proof,
                n,
                root,
                lo,
                hi,
                subtree,
            }
        }),
        (random_proof(), s(), h(), s(), h()).prop_map(
            |(proof, tree_size, root, leaf_index, leaf)| Case::ClassicIncl {
                proof,
                tree_size,
                root,
                leaf_index,
                leaf
            }
        ),
        (random_proof(), s(), h(), s(), h()).prop_map(|(proof, n, root, m, m_hash)| {
            Case::ClassicCons {
                proof,
                n,
                root,
                m,
                m_hash,
            }
        }),
    ]
    .boxed()
}

/// A case, and whether it is an honest one that both sides must accept.
#[derive(Clone, Debug)]
struct Item {
    case: Case,
    /// An unmutated proof from a Rust generator, for a non-degenerate input. Both
    /// the model and Rust must accept it.
    must_accept: bool,
}

impl Item {
    fn plain(case: Case) -> Self {
        Item {
            case,
            must_accept: false,
        }
    }

    fn honest(case: Case, mu: &Mutation, non_degenerate: bool) -> Self {
        Item {
            case,
            must_accept: mu.is_noop() && non_degenerate,
        }
    }
}

fn case_strategy() -> BoxedStrategy<Item> {
    let arith_new = arith_pair().prop_map(|(lo, hi)| Item::plain(Case::SubtreeNew { lo, hi }));
    let arith_split = arith_pair().prop_map(|(lo, hi)| Item::plain(Case::SplitInterval { lo, hi }));
    let mth = (sub_sel(), any::<bool>()).prop_map(|(sel, via_tree)| {
        let (_, lo, hi) = sel.resolve();
        Item::plain(Case::Mth {
            lo,
            hi,
            via_tree: via_tree && lo == 0,
        })
    });
    // An inclusion proof needs a leaf: `hi > lo`.
    let incl = |eval| {
        (sub_sel(), idx_sel(), mutation()).prop_map(move |(sel, idx, mu)| {
            let (_, lo, hi) = sel.resolve();
            Item::honest(incl_case(&sel, &idx, &mu, eval), &mu, hi > lo)
        })
    };
    // Honest consistency proofs exist for every valid input, including `n = 0`.
    let sub_cons = (sub_sel(), mutation())
        .prop_map(|(sel, mu)| Item::honest(sub_cons_case(&sel, &mu), &mu, true));
    let classic_incl = (sub_sel(), idx_sel(), mutation()).prop_map(|(sel, idx, mu)| {
        Item::honest(classic_incl_case(&sel, &idx, &mu), &mu, sel.n > 0)
    });
    let classic_cons = (sub_sel(), mutation())
        .prop_map(|(sel, mu)| Item::honest(classic_cons_case(&sel, &mu), &mu, true));
    prop_oneof![
        3 => arith_new,
        3 => arith_split,
        1 => mth,
        2 => incl(true),
        4 => incl(false),
        5 => sub_cons,
        3 => classic_incl,
        5 => classic_cons,
        2 => garbage_case().prop_map(Item::plain),
    ]
    .boxed()
}

// ---------------------------------------------------------------------------
// Running
// ---------------------------------------------------------------------------

#[derive(Default)]
struct OpStats {
    cases: u64,
    accept: u64,
    precondition: u64,
    proof: u64,
    d1: u64,
}

#[derive(Default)]
struct Stats {
    ops: BTreeMap<&'static str, OpStats>,
    /// Honest cases that both sides were required to accept (and did).
    honest: u64,
}

impl Stats {
    fn record(&mut self, op: &'static str, tag: Tag) {
        let s = self.ops.entry(op).or_default();
        s.cases += 1;
        match tag {
            Tag::Accept => s.accept += 1,
            Tag::Precondition => s.precondition += 1,
            Tag::Proof => s.proof += 1,
            Tag::D1 => s.d1 += 1,
        }
    }

    fn d1_total(&self) -> u64 {
        self.ops.values().map(|s| s.d1).sum()
    }

    fn report(&self) -> String {
        let mut out = format!(
            "{:<36}{:>8}{:>8}{:>14}{:>8}{:>6}\n",
            "operation", "cases", "accept", "precondition", "proof", "D1"
        );
        let none = OpStats::default();
        for op in OPS {
            let s = self.ops.get(op).unwrap_or(&none);
            writeln!(
                out,
                "{op:<36}{:>8}{:>8}{:>14}{:>8}{:>6}",
                s.cases, s.accept, s.precondition, s.proof, s.d1
            )
            .unwrap();
        }
        out
    }
}

/// Run one case against the oracle. `Err` is a mismatch, fully described.
fn check_case(oracle: &mut Oracle, case: &Case) -> Result<Tag, String> {
    if let Case::GenFailure(what) = case {
        return Err(what.clone());
    }
    let request = case.request();
    let response = oracle.ask(request.clone());
    let rust = run_rust_catching(case);
    compare(case, &response, &rust).map_err(|why| {
        let mut req = request.clone();
        req.as_object_mut().map(|o| o.remove("id"));
        format!("{why}\n  request: {req}\n  oracle:  {response}\n  rust:    {rust:?}")
    })
}

fn config() -> Config {
    let mut config = Config::default();
    // `Config::default()` already reads `PROPTEST_CASES`.
    if std::env::var_os("PROPTEST_CASES").is_none() {
        config.cases = DEFAULT_CASES;
    }
    // A failure is reported as a replayable JSON line, not a regression file.
    config.failure_persistence = None;
    config
}

fn seed() -> u64 {
    std::env::var("TLOG_LEAN_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| {
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
                .try_into()
                .unwrap_or(0)
        })
}

fn rng(seed: u64) -> TestRng {
    let mut bytes = [0_u8; 32];
    for (i, chunk) in bytes.chunks_mut(8).enumerate() {
        chunk.copy_from_slice(&seed.wrapping_add(u64::try_from(i).unwrap()).to_le_bytes());
    }
    TestRng::from_seed(RngAlgorithm::ChaCha, &bytes)
}

fn hash_name() -> &'static str {
    if cfg!(feature = "sha384") {
        "sha384"
    } else {
        "sha256"
    }
}

/// The known divergence D1, as explicit deterministic cases.
fn d1_cases() -> Vec<(Case, bool)> {
    let other_root = record_hash(b"not the empty hash");
    let mut cases = vec![];
    for root in [other_root, seed_hash(1), Hash([0; HASH_SIZE])] {
        cases.push((
            Case::SubCons {
                proof: vec![],
                n: 0,
                root,
                lo: 0,
                hi: 0,
                subtree: EMPTY_HASH,
            },
            true,
        ));
        cases.push((
            Case::ClassicCons {
                proof: vec![],
                n: 0,
                root,
                m: 0,
                m_hash: EMPTY_HASH,
            },
            true,
        ));
    }
    // Controls: with root == HASH() both sides accept.
    cases.push((
        Case::SubCons {
            proof: vec![],
            n: 0,
            root: EMPTY_HASH,
            lo: 0,
            hi: 0,
            subtree: EMPTY_HASH,
        },
        false,
    ));
    cases.push((
        Case::ClassicCons {
            proof: vec![],
            n: 0,
            root: EMPTY_HASH,
            m: 0,
            m_hash: EMPTY_HASH,
        },
        false,
    ));
    cases
}

/// The Rust side of D1 needs no oracle: Rust demands `root == HASH()` at `n == 0`.
#[test]
fn rust_stricter_at_n0_rust_side() {
    for (case, diverges) in d1_cases() {
        let rust = run_rust(&case);
        if diverges {
            assert!(
                matches!(rust, RustResult::Err(ErrClass::InvalidProof)),
                "Rust stricter at n = 0 (root must equal HASH()): {case:?} gave {rust:?}"
            );
            assert!(case.is_d1_pattern());
        } else {
            assert!(matches!(rust, RustResult::Accept), "{case:?} gave {rust:?}");
            assert!(!case.is_d1_pattern());
        }
    }
}

/// Known divergence D1, with the oracle: Rust stricter at n = 0 (root must equal
/// `HASH()`). The model accepts any root there; Rust rejects.
fn check_d1(oracle: &mut Oracle) {
    for (case, diverges) in d1_cases() {
        let response = oracle.ask(case.request());
        let rust = run_rust(&case);
        assert_eq!(
            response["accept"],
            json!(true),
            "the model should accept: {case:?} -> {response}"
        );
        if diverges {
            assert!(
                matches!(rust, RustResult::Err(ErrClass::InvalidProof)),
                "Rust stricter at n = 0 (root must equal HASH()): {case:?} gave {rust:?}"
            );
            assert_eq!(
                compare(&case, &response, &rust),
                Ok(Tag::D1),
                "D1 pattern not recognized"
            );
        } else {
            assert!(matches!(rust, RustResult::Accept), "{case:?} gave {rust:?}");
            assert_eq!(compare(&case, &response, &rust), Ok(Tag::Accept));
        }
    }
}

#[test]
#[ignore = "requires Lean oracle; set TLOG_LEAN_ORACLE"]
fn lean_oracle_differential() {
    let Some(path) = oracle_path() else {
        eprintln!("lean_oracle: TLOG_LEAN_ORACLE is not set; skipping");
        return;
    };
    let started = Instant::now();
    let mut oracle = Oracle::spawn(&path);
    let seed = seed();
    let config = config();
    eprintln!(
        "lean_oracle: hash={} cases={} seed={seed} (TLOG_LEAN_SEED={seed} to replay)",
        hash_name(),
        config.cases
    );

    check_d1(&mut oracle);

    let oracle = RefCell::new(oracle);
    let stats = RefCell::new(Stats::default());
    let mut runner = TestRunner::new_with_rng(config, rng(seed));
    let result = runner.run(&case_strategy(), |item| {
        let case = &item.case;
        let tag = check_case(&mut oracle.borrow_mut(), case).map_err(TestCaseError::fail)?;
        if item.must_accept && tag != Tag::Accept {
            return Err(TestCaseError::fail(format!(
                "an honest proof from a Rust generator was rejected ({tag:?}): {case:?}\n  request: {}",
                case.request()
            )));
        }
        let mut stats = stats.borrow_mut();
        stats.record(case.op(), tag);
        stats.honest += u64::from(item.must_accept);
        Ok(())
    });
    let stats = stats.into_inner();
    eprintln!(
        "lean_oracle: hash={} seed={seed} wall={:.1?}\n{}D1 occurrences in random runs (expected, known divergence): {}\nhonest Rust-generated proofs accepted by both sides: {}",
        hash_name(),
        started.elapsed(),
        stats.report(),
        stats.d1_total(),
        stats.honest
    );
    match result {
        Ok(()) => {}
        Err(TestError::Fail(reason, item)) => {
            let line = item.case.request();
            let line = if line.is_null() {
                "(no request: see above)".into()
            } else {
                line.to_string()
            };
            panic!(
                "MISMATCH between tlog_core and the Lean oracle (hash={}, seed={seed})\n{reason}\n\
                 replay: echo '{line}' | lake exe tlog-oracle --hash {}",
                hash_name(),
                hash_name()
            );
        }
        Err(TestError::Abort(reason)) => panic!("proptest aborted: {reason}"),
    }
}
