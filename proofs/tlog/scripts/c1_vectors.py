"""Check `tlog-check --dump-c1` output against PLANTS-09 Appendix C.1.

Reads the symbolic dump on stdin. Each hash is a leaf interval [a,b); this
script computes MTH(D[a:b]) with SHA-256 per RFC 9162 §2.1.1 (leaves
d[i] = bytes([i])) and accumulates the four rolling hashes of C.1.1-C.1.4.
"""
import hashlib
import sys

EXPECTED = {
    "C1": "b82806ad4265bb151c1119c0f4db437bb4d1a1f887b3a7fba1cd4ebf552e3e81",
    "C2": "ac2a8f989e44d99e399db448050ff5f19757df53cfb716aa81015d3955d8163f",
    "C3": "10fa99b37bf9bf9ffa26b412fbd98bd75363256d0b75d61bc4538b9c9c5a0a74",
    "C4": "7fd9c8b926e9d2b5cf831560e8ce295a5ef97ad5c5ede4ea0dea28a8c8fc8bb0",
}
_memo = {}


def mth(a, b):
    if (a, b) in _memo:
        return _memo[(a, b)]
    n = b - a
    if n == 0:
        h = hashlib.sha256(b"").digest()
    elif n == 1:
        h = hashlib.sha256(b"\x00" + bytes([a])).digest()
    else:
        k = 1
        while k * 2 < n:
            k *= 2
        h = hashlib.sha256(b"\x01" + mth(a, a + k) + mth(a + k, b)).digest()
    _memo[(a, b)] = h
    return h


def hexsym(tok):
    if tok == "E":
        return hashlib.sha256(b"").hexdigest()
    if tok == "BAD":
        raise SystemExit("BAD hash structure in dump")
    a, b = tok[1:-1].split(",")
    return mth(int(a), int(b)).hex()


acc = {k: hashlib.sha256() for k in EXPECTED}
counts = {k: 0 for k in EXPECTED}
for line in sys.stdin:
    f = line.split()
    kind = f[0]
    counts[kind] += 1
    if kind == "C1":
        s = f"[{f[1]}, {f[2]}) {hexsym(f[3])}\n"
    elif kind == "C2":
        s = f"{f[1]} [{f[2]}, {f[3]})" + "".join(" " + hexsym(t) for t in f[4:]) + "\n"
    elif kind == "C3":
        s = f"[{f[1]}, {f[2]}) {f[3]}" + "".join(" " + hexsym(t) for t in f[4:]) + "\n"
    else:
        s = f"[{f[1]}, {f[2]}) [{f[3]}, {f[4]})\n"
    acc[kind].update(s.encode())

ok = True
for k, want in EXPECTED.items():
    got = acc[k].hexdigest()
    status = "ok" if got == want else "MISMATCH"
    ok &= got == want
    print(f"{k}: {counts[k]} lines, {got} {status}")
sys.exit(0 if ok else 1)
