"""Cross-check A382518 by direct enumeration, with no layer assumptions.

Use Python 3.10 or later. No third-party packages are needed for the default
run. The optional --fast path uses NumPy and Numba in one thread.
"""

from argparse import ArgumentParser
from collections import Counter
from math import isqrt

# OEIS A382518, published table through n=50.
FIRST = (
    1, 1, 0, 1, 2, 0, 0, 1, 1, 2, 0, 0, 3, 0, 0, 1, 3, 1, 0, 2,
    0, 0, 0, 0, 3, 4, 0, 0, 3, 0, 0, 1, 0, 4, 0, 1, 3, 0, 0, 2,
    3, 0, 0, 0, 2, 0, 0, 0, 1, 4,
)


def direct(limit):
    """Enumerate the two smaller sides as the pair of distances from a vertex."""
    vectors = [[] for _ in range(limit + 1)]
    for x in range(1, isqrt(limit) + 1):
        for y in range(x + 1):
            n = x*x + y*y
            if n > limit:
                break
            vectors[n].append((x, y))
    colors = [0] * (limit + 1)
    for n, longest in enumerate(vectors):
        if not longest:
            continue
        blocked = set()
        radius = isqrt(n)
        for x, y in longest:
            for u in range(x-radius, radius+1):
                for v in range(y-radius, radius+1):
                    a = u*u + v*v
                    b = (x-u)*(x-u) + (y-v)*(y-v)
                    if a < b < n and x*v != y*u and colors[a] == colors[b]:
                        blocked.add(colors[a])
        k = 1
        while k in blocked:
            k += 1
        colors[n] = k
    return colors


def fast(limit):
    import os
    os.environ["NUMBA_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    import numpy as np
    from numba import njit

    @njit
    def compiled(nmax, side):
        colors = np.zeros(nmax+1, dtype=np.int32)
        head = np.zeros(nmax+1, dtype=np.int32)
        tail = np.zeros(side*side, dtype=np.int32)
        blocked_at = np.zeros(nmax+2, dtype=np.int32)
        for x in range(1, side):
            for y in range(x+1):
                n = x*x + y*y
                if n > nmax:
                    break
                index = x*side+y
                tail[index] = head[n]
                head[n] = index
        radius = 0
        for n in range(1, nmax+1):
            if (radius+1)*(radius+1) <= n:
                radius += 1
            index = head[n]
            if index == 0:
                continue
            while index:
                x, y = index // side, index % side
                index = tail[index]
                for u in range(x-radius, radius+1):
                    for v in range(y-radius, radius+1):
                        a = u*u + v*v
                        b = (x-u)*(x-u) + (y-v)*(y-v)
                        if a < b < n and x*v != y*u and colors[a] == colors[b]:
                            blocked_at[colors[a]] = n
            k = 1
            while blocked_at[k] == n:
                k += 1
            colors[n] = k
        return colors

    colors = compiled(limit, isqrt(limit)+1).tolist()
    if colors[:201] != direct(200):
        raise ValueError("the compiled enumerator disagrees with the Python reference")
    return colors


def candidates(n, k):
    """The five candidates in the fourth-root gap argument."""
    residue_u, residue_t = {3: (1, 1), 4: (0, 2), 5: (2, 2)}[k]
    r = isqrt(2*n)
    u = r - (r-residue_u) % 4
    w = isqrt(2*n-u*u)
    t = w + 1 + (residue_t-w-1) % 4
    return [(u*u+(t+4*i)**2)//2 for i in range(5)]


def check(colors):
    if tuple(colors[1:51]) != FIRST:
        raise ValueError("disagreement with the published values")
    if [n for n, k in enumerate(colors[:161]) if k == 6] != [80, 160]:
        raise ValueError("unexpected start of bin 6")
    for n, k in enumerate(colors):
        if k >= 3 and min(6, k) != {1: 3, 2: 4, 4: 5}.get(n & -n, 6):
            raise ValueError(f"layer disagreement at {n}")
    tested = 0
    for n in range(128, len(colors)):
        z = isqrt(isqrt(n))
        z += z**4 < n
        for k in (3, 4, 5):
            choices = candidates(n, k)
            if not n < choices[0] <= choices[-1] <= n+68*z+200:
                raise ValueError(f"interval construction at {n}, bin {k}")
            if choices[-1] >= len(colors):
                continue
            if all(colors[m] != k for m in choices):
                raise ValueError(f"diagonal test at {n}, bin {k}")
            tested += 1
    counts = Counter(colors[1:])
    print(f"Verified through {len(colors)-1}, including {tested} complete diagonal tests.")
    for k in (3, 4, 5):
        lengths = [n for n, c in enumerate(colors) if c == k]
        gap = max(b-a for a, b in zip(lengths, lengths[1:]))
        print(f"Bin {k} contains {counts[k]} lengths, maximum observed successive gap {gap}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2000)
    parser.add_argument("--fast", action="store_true", help="use NumPy and Numba")
    args = parser.parse_args()
    if args.limit < 200:
        parser.error("the finite seed checks need --limit of at least 200")
    check(fast(args.limit) if args.fast else direct(args.limit))
