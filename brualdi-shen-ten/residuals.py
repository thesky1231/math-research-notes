"""Verify both exceptional lists using only exact arithmetic and cell witnesses."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
from math import gcd
import json
from witness import ALL, COLS, ROWS, certified, five, profile, sign, totals, save_table

V = {x: tuple(sign(x, i) for i in ROWS) for x in COLS}


def rank(L):
    a = [[Fraction(z) for z in V[x]] for x in L]
    i = 0
    for c in ROWS:
        p = next((j for j in range(i, len(a)) if a[j][c]), None)
        if p is None:
            continue
        a[i], a[p] = a[p], a[i]
        for j in range(i+1, len(a)):
            q = a[j][c] / a[i][c]
            a[j] = [z-q*y for z, y in zip(a[j], a[i])]
        i += 1
    return i


@lru_cache(maxsize=25000)
def compress5(L):
    return profile(L) in allowed


def zero4(L):
    a, b, c, d = L
    return ((a ^ b ^ c ^ d) == 0 and (a & b) == (ALL ^ (c | d)))


def blocked(L, x):
    if ALL-x in L:
        return True
    if any(zero4(t+(x,)) for t in combinations(L, 3)):
        return True
    return any(compress5(t+(x,)) for t in combinations(L, 4))


def lift7(L):
    for t in combinations(L, 7):
        if all(abs(z) == 1 for z in totals(t)) and certified(t):
            return t
    return None


def star(L, w):
    if len(L) != 6 or sorted(w) != [1]*5+[3]:
        return None
    h = L[w.index(3)]
    pos = set()
    neg = set()
    for x in L:
        if x != h:
            assert (x & h).bit_count() == 1
            pos.add(x & h)
            neg.add(ALL ^ (x | h))
    assert len(pos) == len(neg) == 5
    return h


def allstars():
    for h in COLS:
        pos = tuple(1 << j for j in ROWS if (h >> j) & 1)
        neg = tuple(1 << j for j in ROWS if not (h >> j) & 1)
        for P in permutations(pos):
            yield (h,) + tuple((ALL ^ h ^ p ^ q) for p, q in zip(P, neg))


def check_stars():
    # All stars are equivalent under row permutations. Fix one.
    L = next(allstars())
    assert certified(L + (L[0],))
    free = set(L) | {x for x in COLS if not blocked(L, x)}
    compatible = 0
    checked = 0
    for star2 in allstars():
        checked += 1
        if not free.issuperset(star2):
            continue
        U = L
        for x in star2:
            if x in U:
                continue
            if blocked(U, x):
                break
            U += (x,)
        else:
            assert star2[0] == L[0]
            compatible += 1
    print("Star pairs with one fixed:", checked, "unexcluded:", compatible)
    assert checked == 30240 and compatible == 120


def dot(u, x):
    return sum(a*b for a, b in zip(u, V[x]))


def weights():
    for size in range(1, 11):
        for slots in combinations(ROWS, size):
            for vals in product((-1, 1), repeat=size):
                z = [0]*10
                for i, v in zip(slots, vals):
                    z[i] = v
                yield tuple(z)


def separator(L, w):
    # A second copy of one of the columns sometimes needs a seven-column lift.
    h = L[w.index(max(w))]
    extra = None if blocked(L, h) else lift7(L + (h,))
    candidates = [x for x in COLS if (x != h or extra is None) and not blocked(L, x)]
    b = totals(L)
    for a in weights():
        if sum(t*v for t, v in zip(a, b)) <= 0:
            continue
        if all(dot(a, x) >= 0 for x in candidates):
            # Recheck the displayed certificate over all 252 possible additions.
            assert sum(dot(a, x) for x in L) > 0
            for x in COLS:
                if dot(a, x) < 0:
                    assert blocked(L, x) or (x == h and extra is not None
                                            and certified(extra)
                                            and Counter(extra) <= Counter(L + (x,)))
            return {"kind": "separator", "weights": a, "extra": extra}
    raise AssertionError(("No separator", L, w))


def check_line(L, w):
    assert len(set(L)) == len(L) and 4 <= len(L) <= 10
    assert all(x in V and ALL-x not in L for x in L)
    assert min(w) >= 1 and gcd(*w) == 1
    assert all(sum(a*sign(x, i) for x, a in zip(L, w)) == 0 for i in ROWS)
    assert rank(L) == len(L)-1
    assert not any(compress5(t) for t in combinations(L, 5))
    if len(L) == 4:
        assert zero4(L) and certified(L)
        return {"kind": "balanced4"}
    h = star(L, w)
    if h is not None:
        assert certified(L+(h,))
        return {"kind": "star", "centre": h}
    t = lift7(L)
    if t:
        assert Counter(t) <= Counter(L)
        return {"kind": "seven", "block": t}
    return separator(L, w)


def run(stem):
    summary, counts = [], Counter()
    lines = Path(stem+".log").read_text(encoding="utf-8-sig").splitlines()
    by_size, reported = Counter(), Counter()
    for line in lines:
        if line.startswith("t="):
            record = {part.split("=")[0]: int(part.split("=")[1]) for part in line.split()}
            assert record["circ"] == record["good"] + record["except"]
            reported[record["t"]+1] += record["except"]
            continue
        assert line.startswith("C")
        L, w = tuple(zip(*(tuple(map(int, term.split(":"))) for term in line.split()[1:])))
        by_size[len(L)] += 1
        result = check_line(L, w)
        counts[result["kind"]] += 1
        if result.get("extra"):
            counts["needs repeated column lift"] += 1
        summary.append({"masks": L, "multiplicities": w, **result})
    assert by_size == reported and lines[-1].startswith("t=9 ")
    assert len(summary) == {"first": 137, "second": 245}[stem]
    print(stem, "residuals", len(summary), dict(sorted(counts.items())), flush=True)
    Path(stem+"-certificates.json").write_text(json.dumps(summary, indent=1)+"\n", encoding="ascii")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    allowed = five()
    old = Path("five.h").read_text(encoding="ascii")
    save_table(allowed)
    assert old == Path("five.h").read_text(encoding="ascii")
    check_stars()
    run("first")
    run("second")
    print("All local witnesses and separation certificates verified.")
