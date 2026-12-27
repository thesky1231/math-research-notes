"""Construct and replay a directed rectangle decomposition at height ten.

Input arguments are the decimal column masks (bit 0 is row 0).
Without arguments this runs a small regression suite. No numeric solver
or third-party module is needed.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys
from witness import COLS, ROWS, cover, num, profile, sign, totals, verify
from residuals import lift7, zero4


def accepted():
    text = Path(__file__).with_name("five.h").read_text(encoding="ascii")
    # A match is additionally checked on the actual table. The full
    # universal statement was replayed by witness.py and residuals.py.
    return {int(p[:-3]) for p in text.replace(",", " ").split() if p.endswith("ULL")}


def first_relation(L):
    # Incremental exact elimination. Stop at the first dependent column.
    basis = []
    for j, x in enumerate(L[:10]):
        v = [Fraction(sign(x, i)) for i in range(9)]
        a = [Fraction(int(k == j)) for k in range(min(len(L),10))]
        for r, b, q in basis:
            scale = v[r]
            v = [z-scale*y for z,y in zip(v,b)]
            a = [z-scale*y for z,y in zip(a,q)]
        if not any(v):
            return {L[k]: c for k, c in enumerate(a) if c}
        r = next(i for i, z in enumerate(v) if z)
        scale = v[r]
        basis.append((r, [z/scale for z in v], [z/scale for z in a]))
    raise ValueError("Independent positive support in balanced table")


def rays(L):
    residual = {x: Fraction(k) for x,k in Counter(L).items()}
    while residual:
        temp = residual.copy()
        while True:
            relation = first_relation(tuple(temp))
            if all(c>0 for c in relation.values()):
                break
            # Opposite directions occur. Move to a face of the positive cone.
            t = min(temp[x]/a for x,a in relation.items() if a>0)
            for x,a in relation.items():
                temp[x] -= t*a
                if temp[x]==0:
                    del temp[x]
        t = min(residual[x]/a for x,a in relation.items())
        for x,a in relation.items():
            residual[x] -= t*a
            if residual[x]==0:
                del residual[x]
        yield relation


def direct(L):
    seen = set()
    for x in L:
        if (x^1023) in seen:
            return (x,x^1023)
        seen.add(x)
    for t in combinations(L,4):
        if zero4(t):
            return t
    for t in combinations(L,5):
        pr = profile(t)
        if pr is not None and num(*pr) in approved:
            return t


def choose(L):
    seen = set()
    for x in L:
        if (x ^ 1023) in seen:
            return (x,x ^ 1023)
        seen.add(x)
    previous = None
    mult = Counter(L)
    for relation in rays(L):
        F = tuple(relation)
        block = direct(F) or lift7(F)
        if block:
            return block
        h = max(F,key=relation.get)
        if mult[h]>1:
            block = direct(F+(h,)) or lift7(F+(h,))
            if block:
                return block
        for x in sorted(seen):
            if x in F and mult[x] == 1:
                continue
            block = direct(F+(x,))
            if block:
                return block
        if previous:
            block = direct(tuple(sorted(set(previous)|set(F))))
            if block:
                return block
        else:
            previous = F
    raise RuntimeError("No shortening found")


def decompose(L):
    if not all(c in COLS for c in L) or any(totals(L)):
        raise ValueError("Column weights and row sums must be balanced")
    if not L:
        return []
    stack = []
    work = list(L)
    next_label = len(L)
    labels = list(range(len(L)))
    original = dict(enumerate(L))
    while work:
        T = choose(work)
        indices = []
        for c in T:
            i = work.index(c)
            work.pop(i)
            indices.append(labels.pop(i))
        s = totals(T)
        marker = None
        if any(s):
            assert all(abs(x)==1 for x in s)
            z = sum(1 << i for i in ROWS if s[i]==1)
            assert z in COLS
            marker = next_label
            next_label += 1
            original[marker]=z
            labels.append(marker)
            work.append(z)
        stack.append((indices,marker))
    matchings = {}
    while stack:
        indices,marker = stack.pop()
        T = tuple(original[j] for j in indices)
        target = () if marker is None else matchings.pop(marker)
        cert = cover(T,target)
        if cert is None:
            raise RuntimeError("Local lift unavailable")
        verify(T,target,cert)
        for j in indices:
            matchings[j] = []
        for a,b,x,y in cert:
            matchings[indices[a]].append((x,y))
            if b>=0:
                matchings[indices[b]].append((y,x))
    assert set(matchings)==set(range(len(L)))
    waits = defaultdict(list)
    rectangles = []
    for i, pairs in matchings.items():
        for x,y in pairs:
            if waits[y,x]:
                j = waits[y,x].pop()
                rectangles.append((i,j,x,y))
            else:
                waits[x,y].append(i)
    assert not any(waits.values())
    verify(L,(),rectangles)
    return rectangles


def regress():
    # The ten cyclic shifts example also appears in LTS note 3250653 by @yuka30240.
    squares = [
        (), (31,992), tuple((79 << i)%1023 for i in ROWS),
        (914,781,611,724,421,174,59,632,457,342),
    ]
    instances = json.loads(Path(__file__).with_name("first-certificates.json").read_text())
    lengths = Counter()
    for cert in instances:
        masks = tuple(x for x,w in zip(cert["masks"],cert["multiplicities"]) for _ in range(w))
        squares.append(masks)
    for L in squares:
        rects = decompose(L)
        assert 4*len(rects)==10*len(L)
        lengths[len(L)]+=1
    print("Constructed and checked",sum(lengths.values()),"tables. Widths:",dict(sorted(lengths.items())))


approved = accepted()
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    if len(sys.argv)>1:
        L = tuple(map(int,sys.argv[1:]))
        print(json.dumps(decompose(L)))
    else:
        regress()
