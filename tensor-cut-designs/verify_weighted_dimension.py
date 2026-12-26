"""Reproducible finite checks of the spectrum and exact weighted solver.

The imports are from the adjacent module. Uses only Python 3.10+.
The separate vertex check uses the original Gram matrix and rational
elimination, including indefinite and singular endpoints.
"""

from fractions import Fraction as Q
from itertools import combinations
from random import Random

from weighted_dimension import solve, _vertices, _positive_definite


def require(condition, data):
    if not condition:
        raise AssertionError(data)


def gram(b):
    return [[Q(1) if i == j else 1 - (x+y)/2 for j,y in enumerate(b)]
            for i,x in enumerate(b)]


def rank_if_psd(matrix):
    # Successive exact Schur complements. Nonzero off-diagonal entries
    # next to a zero pivot preclude positive semidefiniteness.
    a = [row[:] for row in matrix]
    n = len(a)
    rank = 0
    for i in range(n):
        if a[i][i] < 0:
            return None
        if not a[i][i]:
            if any(a[i][i+1:]):
                return None
            continue
        rank += 1
        for j in range(i+1,n):
            scale = a[j][i]/a[i][i]
            for k in range(i+1,n):
                a[j][k] -= scale*a[i][k]
    return rank


def row(matrix, size):
    signs = [-1]*size + [1]*(len(matrix)-size)
    return sum(x*si*sj for si,line in zip(signs,matrix)
               for sj,x in zip(signs,line))


def unweighted(n, levels):
    delta = [(n-2*s)**2-n for s in levels]
    if min(delta) >= 0:
        return 1
    if max(delta) <= 0:
        return n-1
    if n <= 3 or any(0 < s < n and 2*s != n for s in levels):
        return n
    return 1 if n == 4 else n-1


def check_spectrum():
    count = 0
    for n in range(2, 12):
        for size in range(1, n+2):
            for levels in combinations(range(n+1), size):
                got = solve(n, dict.fromkeys(levels,1)).dimension
                require(got == unweighted(n, levels), (n, levels, got))
                count += 1
    return count


def check_witnesses():
    count = 0
    for n in range(4, 52, 2):
        m = n//2
        for d in [2]+list(range(m+2, n+1)):
            target = 2 if d == 2 else 4
            w = {0: Q(target, n*n-(n-1)*target), m: Q(1)}
            if d != 2:
                k = n-d+1
                t = n-2*k
                w[k] = Q(4)/((t-2)**2 + Q(8*t,d))
            result = solve(n, w)
            require((result.value, result.dimension) == (target,d), (n,d,result))
            if n <= 16:
                # Construct the minimal-rank matrix explicitly even when
                # the solver detects rigidity before entering the polytope.
                k = 1 if d == 2 else d
                b = (Q(0),)*(n-k) + (Q(target,k),)*k
                a = gram(b)
                require(rank_if_psd(a) == d, (n,d,a))
                require(all(v*row(a,s) == target for s,v in w.items()), (n,d,w))
            count += 1
    return count


def check_balanced():
    """Random instances with guaranteed balanced and endpoint equality."""
    rng = Random(607)
    counts = {}
    tested = 0
    for n in [4,6,8]:
        m = n//2
        for total in [Q(1),Q(7,2),Q(4),Q(17,4),Q(n)]:
            for _ in range(12):
                weights = {0: total/(n*n-(n-1)*total), m: Q(1)}
                bounds = {1: Q(-2)}
                for k in range(1,m):
                    t = n-2*k
                    # Prescribe a minimum layer score below or at the mean.
                    mean = t*t-(t-1)*total+2*t*k*total/n
                    threshold = mean * Q(rng.randrange(1,31),30)
                    weights[k] = total/threshold
                    h = (threshold-t*t+(t-1)*total)/(2*t)
                    bounds[k] = max(bounds.get(k,h),h)
                result = solve(n, weights)
                require(result.value == total, (n,weights,result))
                counts[result.reason] = counts.get(result.reason,0)+1

                # Enumerate all support sizes rather than use the formula.
                direct = n
                for r in range(1,n):
                    b = (Q(0),)*(n-r)+(total/r,)*r
                    matrix = gram(b)
                    rank = rank_if_psd(matrix)
                    if rank and all(v*row(matrix,k) >= total for k,v in weights.items()):
                        direct = min(direct,rank)

                # Run the full vertex test, including cases the solver
                # short-circuits. Compare PD tests on different matrices.
                seen = set()
                for b in _vertices(n,total,bounds):
                    if b in seen:
                        continue
                    seen.add(b)
                    matrix = gram(b)
                    require(all(v*row(matrix,k) >= total for k,v in weights.items()),
                            ("vertex constraint",weights,b))
                    rank = rank_if_psd(matrix)
                    require(_positive_definite(b) == (rank == n), ("PD",b,rank))
                    if rank != n:
                        direct = min(direct,n-1)
                    tested += 1
                require(seen and result.dimension == direct,
                        ("dimension",n,weights,result,direct))
    return tested, counts


def main():
    print("Unweighted families", check_spectrum())
    print("Explicit witnesses", check_witnesses())
    tested, counts = check_balanced()
    print("Weighted families", sum(counts.values()))
    print("Vertices cross-checked", tested)
    print("Decisions", counts)


if __name__ == "__main__":
    main()
