"""Exact local certificates for the ten-row reduction. Python 3.10+."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import json
import sys

ROWS = tuple(range(10))
COLS = tuple(c for c in range(1024) if c.bit_count() == 5)
EDGES = tuple(combinations(range(5), 2))
EDGE = {sum(1 << i for i in pair): k for k, pair in enumerate(EDGES)}
ALL = 1023


def sign(c, i):
    return 2 * ((c >> i) & 1) - 1


def totals(L):
    return tuple(sum(sign(c, i) for c in L) for i in ROWS)


def rectangle_options(L, target):
    # Codes (a, b, x, y) with b >= 0 are rectangles in columns a,b.
    # A negative b denotes one requested arc x -> y in column a.
    for a, b in combinations(range(len(L)), 2):
        for x in ROWS:
            if sign(L[a], x) != 1 or sign(L[b], x) != -1:
                continue
            for y in ROWS:
                if sign(L[a], y) == -1 and sign(L[b], y) == 1:
                    mask = (1 << x) | (1 << y)
                    yield (mask << (10*a)) | (mask << (10*b)), (a, b, x, y)
    for z, (x, y) in enumerate(target):
        for a, c in enumerate(L):
            if sign(c, x) == 1 and sign(c, y) == -1:
                mask = (1 << x) | (1 << y)
                yield (mask << (10*a)) | (1 << (10*len(L)+z)), (a, -1, x, y)


def cover(L, target):
    n = 10*len(L) + len(target)
    options = list(rectangle_options(L, target))
    incidence = [0] * n
    for i, (s, _) in enumerate(options):
        while s:
            a = s & -s
            incidence[a.bit_length()-1] |= 1 << i
            s -= a
    conflicts = []
    for s, _ in options:
        b = 0
        while s:
            a = s & -s
            b |= incidence[a.bit_length()-1]
            s -= a
        conflicts.append(b)

    def search(todo, live):
        if not todo:
            return ()
        best, choices, rem = len(options)+1, 0, todo
        while rem:
            a = rem & -rem
            rem -= a
            cand = incidence[a.bit_length()-1] & live
            size = cand.bit_count()
            if not size:
                return None
            if size < best:
                best, choices = size, cand
                if size == 1:
                    break
        while choices:
            a = choices & -choices
            choices -= a
            i = a.bit_length()-1
            witness = search(todo ^ options[i][0], live & ~conflicts[i])
            if witness is not None:
                return (options[i][1],) + witness
        return None

    return search((1 << n)-1, (1 << len(options))-1)


def verify(L, target, witness):
    # Replay the actual cell choices. No bitset routine from search is used here.
    cells = set(product(range(len(L)), ROWS))
    net = Counter()

    def use(a, x, y):
        assert sign(L[a], x) == 1 and sign(L[a], y) == -1
        cells.remove((a, x))
        cells.remove((a, y))
        net[x, y] += 1
        net[y, x] -= 1

    for a, b, x, y in witness:
        use(a, x, y)
        if b >= 0:
            assert a != b
            use(b, y, x)
    assert not cells
    for x, y in target:
        net[x, y] -= 1
        net[y, x] += 1
    assert not any(net.values())


@lru_cache(None)
def certified(L):
    s = totals(L)
    if all(t == 0 for t in s):
        w = cover(L, ())
        if w is None:
            return False
        verify(L, (), w)
        return True
    if any(abs(t) != 1 for t in s):
        return False
    pos = [i for i in ROWS if s[i] == 1]
    neg = [i for i in ROWS if s[i] == -1]
    assert len(pos) == len(neg) == 5
    for p in permutations(neg):
        matching = tuple(zip(pos, p))
        w = cover(L, matching)
        if w is None:
            return False
        verify(L, matching, w)
    return True


def transform(A, perm):
    return tuple(sorted(perm[x] for x in A))


def profile(L):
    assert len(L) == 5
    A, B = [], []
    for i in ROWS:
        p = sum(1 << j for j in range(5) if (L[j] >> i) & 1)
        if p in EDGE:
            A.append(EDGE[p])
        elif (31 ^ p) in EDGE:
            B.append(EDGE[31 ^ p])
        else:
            return None
    assert len(A) == len(B) == 5
    return tuple(sorted(A)), tuple(sorted(B))


def decode(A, B):
    return tuple(sum(1 << i for i, e in enumerate(A+B)
                     if (j in EDGES[e]) == (i < 5)) for j in range(5))


def num(A, B):
    k = 0
    for x in A+B:
        k = (k << 4) + x
    return k


def five():
    perms = [tuple(EDGES.index(tuple(sorted((p[i], p[j])))) for i, j in EDGES)
             for p in permutations(range(5))]
    by_degree = defaultdict(list)
    for A in combinations_with_replacement(ROWS, 5):
        by_degree[tuple(sum(t in EDGES[i] for i in A) for t in range(5))].append(A)
    possible = {(A, B) for group in by_degree.values() for A in group for B in group}
    assert len(possible) == 12904
    # Build the full table of accepted 40-bit codes from positive witnesses only.
    live, allowed, census = possible.copy(), set(), Counter()
    while live:
        A, B = min(live)
        orbit = {(transform(x, p), transform(y, p))
                 for p in perms for x, y in [(A, B), (B, A)]}
        assert orbit <= live
        live -= orbit
        L = decode(A, B)
        assert profile(L) == (A, B) and all(t in COLS for t in L)
        result = certified(L)
        if result:
            allowed.update(orbit)
        irreducible = not any(not any(totals(U)) for k in (2, 4)
                              for U in combinations(L, k))
        census[irreducible, result] += 1
    assert len(allowed) == 10332
    assert len({num(A, B) for A, B in possible}) == len(possible)
    print("Five-column profile count", len(possible), "accepted", len(allowed))
    print("Profiles modulo symmetry (irreducible, universal)", sorted(census.items()))
    return allowed


def save_table(allowed):
    keys = sorted(num(*p) for p in allowed)
    text = "/* Generated by witness.py five. Do not edit. */\n"
    text += "static const unsigned long long accept[] = {\n"
    for start in range(0, len(keys), 8):
        text += "  " + ", ".join(f"{k}ULL" for k in keys[start:start+8]) + ",\n"
    text += "};\n"
    Path("five.h").write_text(text, encoding="ascii")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: assertions are mathematical checks.")
    if sys.argv[1:] == ["five"]:
        save_table(five())
    else:
        raise SystemExit("Usage: python witness.py five")
