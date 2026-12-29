"""Independent integer checks on the last reductions and source interface."""
import ast
import hashlib
import itertools
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.joinpath("QuaternaryA4118")
product = itertools.product


def arithmetic(bad):
    tree = ast.parse(Path(__file__).read_text(encoding="utf8"))
    if bad:
        tree.body.extend(ast.parse("x = 1 / 2").body)
    ops = sum(isinstance(n, (ast.Div, ast.Pow)) or
              isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) or
              isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("float", "complex", "pow", "round")
              for n in ast.walk(tree))
    assert ops == 0
    return "FloatOps=0"


def sources(bad):
    manifest = HERE.joinpath("SHA256SUMS.txt").read_text(encoding="utf8")
    entries = dict(line.split("  ", 1)[::-1] for line in manifest.splitlines())
    files = sorted(ROOT.rglob("*.lean")) + [HERE.joinpath("tools", "AxScan.lean")]
    assert len(files) == 251
    paths = {f.relative_to(HERE).as_posix() for f in files}
    assert paths == {s for s in entries if s.endswith(".lean")}
    for f in files:
        data = f.read_bytes()
        if bad and f.name == "Corollary.lean":
            data += b" "
        assert hashlib.sha256(data).hexdigest() == entries[f.relative_to(HERE).as_posix()]
    return "250 proof hashes + scanner hash"


def interface(bad):
    def normalized(path):
        return " ".join(ROOT.joinpath(path).read_text(encoding="utf8").split())
    base = normalized("CodeFoundation.lean")
    statements = [
        "abbrev Word (q n : Nat) : Type := Fin n → Fin q",
        "def feq {q : Nat} (a b : Fin q) : Bool := Nat.beq a.val b.val",
        "def nb : Bool → Nat | true => 1 | false => 0",
        "def hd {q : Nat} : {n : Nat} → Word q n → Word q n → Nat | 0, _, _ => 0 "
        "| _+1, x, y => nb (!(feq (w0 x) (w0 y))) + hd (tl x) (tl y)",
        "def Far {q n : Nat} (d : Nat) (x y : Word q n) : Prop := d ≤ hd x y ∧ 0 < hd x y",
        "def AllFar {q n : Nat} (d : Nat) (x : Word q n) : List (Word q n) → Prop "
        "| [] => True | y :: ys => Far d x y ∧ AllFar d x ys",
        "def IsCode (q n d : Nat) : List (Word q n) → Prop | [] => True "
        "| x :: xs => AllFar d x xs ∧ IsCode q n d xs",
        "def IsUB (q n d B : Nat) : Prop := ∀ C : List (Word q n), IsCode q n d C → C.length ≤ B",
        "theorem shorten_ub {q n d B : Nat} (hB : IsUB q n d B) : IsUB q (n+1) d (q * B)"]
    assert all(s in base for s in statements)
    top = normalized("Corollary.lean")
    if bad:
        top = top.replace("8 56", "8 55")
    assert "theorem a4_11_8_le_56 : AqIV.IsUB 4 11 8 56 := TriangleWitness.a4_11_8_le_56" in top
    assert "theorem a4_12_8_le_224 : AqIV.IsUB 4 12 8 224 := AqIV.shorten_ub a4_11_8_le_56" in top
    assert 4 * 56 == 224
    modules = {".".join(p.relative_to(HERE).with_suffix("").parts)
               for p in ROOT.rglob("*.lean")}
    imports = set()
    for p in ROOT.rglob("*.lean"):
        imports.update(re.findall(r"^import (\S+)", p.read_text(encoding="utf8"), re.M))
    assert imports - modules == {"Init"}
    return "Fin words, Hamming distance, pairwise separation, IsUB, shortening, Init"


def residual(bad):
    rows = []
    for d, m, p in product(range(2), range(2), range(22)):
        t = 21 - p - m
        if d + m > 1 or t < 0 or 2*p + 3*t + m + d != 57:
            continue
        n = 2*(p + 3*t)
        G = n + (4 if bad else 6)*d
        assert 2*(57-d) - n - 2*p == 2*m
        assert 2*n - 11*16 >= 20 and n+1 >= 99
        assert G == 102 + 2*(d+m)
        rows.append((G, d, p, t, m))
    assert sorted(rows) == [(102, 0, 6, 15, 0), (104, 0, 4, 16, 1), (104, 1, 7, 14, 0)]
    return str(sorted(rows))


def cells(bad):
    penalties = set()
    total = 0
    for row in product(range(13), repeat=4):
        if sum(row) != 12:
            continue
        total += 1
        bill = sum((u-3)*(u-4) for u in row)
        collisions = sum(u*(u-1) for u in row)
        assert bill == sum((u-3)*(u-3) for u in row)
        assert all(2*abs(u-3) <= bill for u in row)
        assert bill == collisions-24
        assert (bill == 0) == (row == (3, 3, 3, 3))
        penalties.add((bill, collisions))
    assert total == 455
    totals = {(0, 0)}
    for _ in range(10):
        totals = {(a+c, b+d) for a, b in totals for c, d in penalties}
    for D, collision in totals:
        cost = 2*12*11 - collision
        assert D == (23 if bad else 24)-cost
    return "455 profiles, D = 24 - cost, " + str(len(totals)) + " aggregate pairs"


def probe(bad):
    bound = 38 if bad else 39
    maximum = max(2*s-r for c, s, r in product(range(17, 25), range(25), range(25))
                  if c <= 2*r and r <= s)
    assert maximum == bound
    assert min(n-u for n in (99, 103, 105) for u in range(0, bound+1, 2)) == 61
    for n in range(53, 106):
        assert (n-19)*28 > 18*(n-1) and n > 2*21+1
    assert 52+8 < 61
    return "support <= 39, odd slice >= 61 > 60"


def switch(bad):
    mod = 5 if bad else 3
    assert (11+3*11*11+2*11+11) % mod == mod-1
    assert [(11+44*i) % mod for i in (0, 1)] == [mod-1, 1]
    assert (34-2*6, (21-1) % mod) == (22, mod-1)
    assert (-1 if 22 % 2 else 1) != -1
    for a, u, w in product((1, 2), range(2), range(2)):
        z, probe_value = 11*(1+a), 44*(u+a*w)
        if u and probe_value % mod == 0:
            assert a == 2 and w
        if a == 1:
            assert ((probe_value-z) % mod == 0) == bool(u and w)
            assert ((probe_value+z) % mod == 0) == (u != w)
    for a in range(4):
        assert ((8+8*a) % mod == 0) == (a == 2)
    return "mod-3 switch, signs and triangle"


def loads(bad):
    cap = []
    count = 0
    relaxed = []
    for h in range(12):
        assert 4*h*(30-4*h) == 225-(4*h-15)*(4*h-15) < 240
        gains = [0]
        for g, D, M in product(range(1, 9), range(9), range(12*h+1)):
            if D+g > 8 or 6*h+18 > D+2*M:
                continue
            if h >= 3 and g % 2 == D % 2 == 0 and h*g >= 20 and M+16+g <= 37+h:
                relaxed.append((h, g, D, M))
            if M+16+g > 36+h:
                continue
            count += 1
            assert 4*h+3*g <= 30
            gains.append(g)
        cap.append(h*max(gains))
    assert relaxed == [(5, 4, 4, 22)]
    assert count == 519 and max(cap) == 18
    assert max(cap) < (18 if bad else 20)
    return "519 scalar profiles, maximum 18 < 20, relaxed " + str(relaxed)


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ["--force-fail"]):
        sys.exit("Run python3 verify.py [--force-fail] without optimization")
    tests = [arithmetic, sources, interface, residual, cells, probe, switch, loads]
    forced = bool(sys.argv[1:])
    failures = 0
    for test in tests:
        try:
            print(test.__name__, test(forced))
        except AssertionError:
            failures += 1
            print("REJECTED", test.__name__)
    print("BAD=" + str(failures), "LAYERS=" + str(len(tests)))
    if forced:
        sys.exit(1 if failures == len(tests) else 2)
    sys.exit(int(failures != 0))
