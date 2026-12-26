"""Build the two simple 2-(63,32,1584) designs and verify exact certificates.

All arithmetic is integral. No floating point SDP optimizer is used.
The connected graphs certify rigidity via the proof in README.md.
"""
from collections import Counter
from itertools import combinations
from random import Random

Q = 64
POINTS = tuple(range(1, Q))
V = frozenset(POINTS)
HALF = Q // 2
COPIES = 3
N = COPIES * (HALF + 1)


def walsh_blocks():
    return [frozenset(x for x in POINTS if (a & x).bit_count() % 2)
            for a in POINTS]


def star_closure(blocks):
    result = list(blocks)
    for block in blocks:
        result.extend((V - block) | {x} for x in block)
    return result


def check_design(blocks):
    b = N * len(V)
    assert len(blocks) == len(set(blocks)) == b
    assert all(block <= V and len(block) == HALF for block in blocks)
    counts = Counter(x for block in blocks for x in block)
    assert set(counts) == V and set(counts.values()) == {N * HALF}
    pair_counts = Counter(pair for block in blocks for pair in combinations(sorted(block), 2))
    assert len(pair_counts) == len(V) * (len(V) - 1) // 2
    assert set(pair_counts.values()) == {N * Q // 4}


def relabel(blocks, permutation):
    return [frozenset(permutation[x] for x in block) for block in blocks]


def inverse(permutation):
    assert frozenset(permutation) == V and frozenset(permutation.values()) == V
    return {y: x for x, y in permutation.items()}


def check_rigidity(permutations):
    # The matching at j links x with the point labelled x XOR j
    # in each of the three coordinate systems.
    inverses = list(map(inverse, permutations))
    for j in POINTS:
        neighbors = {x: [] for x in V - {j}}
        for x in neighbors:
            for perm, inv in zip(permutations, inverses):
                y = perm[inv[x] ^ inv[j]]
                assert y != x and y in neighbors
                neighbors[x].append(y)
        reached = {min(neighbors)}
        todo = list(reached)
        while todo:
            x = todo.pop()
            for y in neighbors[x]:
                if y not in reached:
                    reached.add(y)
                    todo.append(y)
        if reached != V - {j}:
            return False
    return True


def rigid_example(blocks):
    rng = Random(20261227)
    closure = star_closure(blocks)
    for attempt in range(100):
        perms = [dict(zip(POINTS, POINTS))]
        perms.extend(dict(zip(POINTS, rng.sample(POINTS, len(V))))
                     for _ in range(COPIES - 1))
        if not check_rigidity(perms):
            continue
        sample = [b for p in perms for b in relabel(closure, p)]
        if len(sample) != len(set(sample)):
            continue
        check_design(sample)
        print("Rigid example, seed 20261227, zero-based trial", attempt)
        print("Connected matching unions:", len(V))
        return sample
    raise RuntimeError("No rigid example in the deterministic search")


def phase_labels():
    # Multiplication by X modulo X^6+X+1. Check the entire orbit.
    colors = {}
    z = 1
    for i in range(Q - 1):
        assert z != 0 and z not in colors
        colors[z] = i % 3
        z <<= 1
        if z >= Q:
            z ^= Q + 3
    assert z == 1 and frozenset(colors) == V
    assert Counter(colors.values()) == {0: 21, 1: 21, 2: 21}
    return colors


def plane_example(blocks):
    colors = phase_labels()
    cells = [[j for j in POINTS if colors[j] == c] for c in range(3)]
    rng = Random(2482518)
    family = set()
    for _ in range(500):
        perm = {}
        for cell in cells:
            perm.update(zip(cell, rng.sample(cell, len(cell))))
        orbit = relabel(blocks, perm)
        if family.isdisjoint(orbit):
            family.update(orbit)
        if len(family) == N * len(V):
            break
    check_design(family)
    for block in family:
        a, b, c = (sum(1 - 2 * (j in block) for j in cell) for cell in cells)
        # Squared absolute value of a + b omega + c omega^2.
        assert a*a + b*b + c*c - a*b - b*c - c*a == Q
    print("Plane example, all signed squared lengths:", Q)
    return family


if __name__ == "__main__":
    seed = walsh_blocks()
    high = rigid_example(seed)
    low = plane_example(seed)
    assert set(high) != low
    print("Both families have", len(high), "distinct blocks of size", HALF)
    print("Every pair occurs", N * Q // 4, "times.")
    print("Minimum optimal dimensions by the two certificates:", 2, "and", Q - 2)
