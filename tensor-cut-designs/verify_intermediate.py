"""Exact certificates for intermediate dimensions on 15 or 63 points.

Python 3.10+, standard library only. The relabelings are specified by a
fixed seed or an explicit list and checked directly. No numerical matrix rank or SDP is used.
"""

from collections import Counter
from itertools import combinations
from random import Random


def projective_classes(q, s):
    """Nonzero points on the one-dimensional F_s-subspaces, via powers of X."""
    if (q, s) not in ((16,4), (64,4), (64,8)):
        raise ValueError((q,s))
    powers = []
    x = 1
    for _ in range(q-1):
        powers.append(x)
        x <<= 1
        if x >= q:
            x ^= q + 3  # X^4+X+1 or X^6+X+1.
    assert x == 1 and sorted(powers) == list(range(1,q))
    h = (q-1)//(s-1)
    cells = [tuple(sorted(powers[k::h])) for k in range(h)]
    assert len(cells) == h and all(len(c) == s-1 for c in cells)
    for c in cells:
        assert all((a ^ b) in c for a,b in combinations(c,2))
    return cells


def enlarged(q):
    X = frozenset(range(1,q))
    ordinary = [frozenset(x for x in X if (x & a).bit_count() % 2) for a in range(1,q)]
    blocks = ordinary + [(X - b) | {j} for b in ordinary for j in b]
    assert len(blocks) == len(set(blocks)) == (q-1)*(q//2+1)
    return blocks


def permute(cells, rng):
    result = [0]*(1+sum(map(len,cells)))
    for src,dst in zip(cells,rng.sample(cells,len(cells))):
        for x,y in zip(src,rng.sample(dst,len(dst))):
            result[x] = y
    return tuple(result)


def inverse(p):
    assert sorted(p) == list(range(len(p))) and p[0]==0
    back = [0]*len(p)
    for i,x in enumerate(p):
        back[x] = i
    return tuple(back)


def connected(j, outside, maps):
    reached = {min(outside)}
    todo = list(reached)
    while todo:
        x = todo.pop()
        for p,back in maps:
            y = p[back[x] ^ back[j]]
            assert y in outside and y != x
            if y not in reached:
                reached.add(y)
                todo.append(y)
    return reached == outside


def representatives(q, cells, perms):
    maps = [(p,inverse(p)) for p in perms]
    reps = []
    for c in cells:
        outside = set(range(1,q)).difference(c)
        good = next((j for j in c if connected(j, outside, maps)), None)
        if good is None:
            return None
        reps.append(good)
    return reps


def pair_graph(q, cells, perms):
    """Traverse the cross-class unordered pairs through both triple systems."""
    label = {x:i for i,c in enumerate(cells) for x in c}
    vertices = {(x,y) for x,y in combinations(range(1,q),2) if label[x] != label[y]}
    maps = [(p,inverse(p)) for p in perms]
    start = min(vertices)
    parent = {start:(start,0)}
    todo = [start]
    for x,y in todo:
        for j,(p,back) in enumerate(maps):
            z = p[back[x] ^ back[y]]
            for a in (x,y):
                nxt = tuple(sorted((a,z)))
                assert nxt in vertices
                if nxt not in parent:
                    parent[nxt] = ((x,y),j)
                    todo.append(nxt)
    return parent if len(parent)==len(vertices) else None


def check(q,s,perms,base,cells):
    available = set(cells)
    for p in perms:
        assert {tuple(sorted(p[x] for x in c)) for c in cells} == available
    reps = representatives(q,cells,perms)
    if reps is None:
        cert = pair_graph(q,cells,perms)
        if cert is None:
            return None
        reps = [c[0] for c in cells]
        print(f"The cross-class graph on {len(cert)} unordered pairs is connected.")
    allblocks = {frozenset(p[x] for x in b) for p in perms for b in base}
    if len(allblocks) != len(base)*len(perms):
        return None
    assert all(len(b) == q//2 for b in allblocks)
    counts = Counter(pair for b in allblocks for pair in combinations(sorted(b),2))
    assert len(counts) == (q-1)*(q-2)//2
    pair_count = len(perms)*(q//2+1)*q//4
    assert set(counts.values()) == {pair_count}
    H = len(cells)
    for b in allblocks:
        sums = [sum(1 - 2*(x in b) for x in c) for c in cells]
        # Simplex squared norm = (H * sum a_i^2 - (sum a_i)^2)/(H-1).
        assert H*sum(a*a for a in sums)-sum(sums)**2 == q*(H-1)
    return len(allblocks), pair_count, reps


def search(q, s, copies, seed=20261227, attempts=1500):
    base = enlarged(q)
    cells = projective_classes(q,s)
    rng = Random(seed)
    for trial in range(attempts):
        permutations = [tuple(range(q))]
        permutations.extend(permute(cells,rng) for _ in range(copies-1))
        witness = check(q,s,permutations,base,cells)
        if witness is not None:
            n,lam,reps = witness
            print(f"v={q-1}, s={s}, blocks={n}, lambda={lam}, minimum dimension={len(reps)-1}, trial={trial}")
            print("Connected external representatives:", reps)
            return permutations, reps
    raise RuntimeError(f"No witness in {attempts} trials for q={q},s={s}")


if __name__ == "__main__":
    p15 = (0,1,2,9,11,8,6,7,13,10,3,15,12,5,14,4)
    cert = check(16,4,[tuple(range(16)),p15],enlarged(16),projective_classes(16,4))
    assert cert is not None and cert[:2]==(270,72)
    print("v=15, s=4, blocks=270, lambda=72, minimum dimension=4")
    search(64,8,3)
    search(64,4,3)
