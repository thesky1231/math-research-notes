"""Exact optimum and least Euclidean dimension for weighted complete layers.

Python 3.10+, standard library only. A weight multiplies the squared norm.
Call solve(n, {layer: rational_weight, ...}) or run this file as a script.
See WeightedDimensions.md for the proof, scope and time complexity.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations


@dataclass(frozen=True)
class Answer:
    value: Q
    interval: tuple[Q, Q]
    dimension: int
    reason: str
    # A point attaining the minimum rank, or a non-PD endpoint of the
    # segment from the uniform vector to a singular optimum.
    b: tuple[Q, ...] | None = None


def _normalize(n, weights):
    if not isinstance(n, int) or n < 2 or not weights:
        raise ValueError("Require n >= 2 and a nonempty layer family")
    out = {}
    for k, w in weights.items():
        if not isinstance(k, int) or not 0 <= k <= n:
            raise ValueError("Layer outside 0,...,n")
        if isinstance(w, float):
            raise TypeError("Use an integer, Fraction or exact string weight")
        w = Q(w)
        if w < 0:
            raise ValueError("Dimension theorem requires nonnegative weights")
        k = min(k, n-k)
        out[k] = min(w, out.get(k, w))
    return out


def _value(n, w):
    left = Q(-1, n-1)
    lines = {k: (n*v, v*((n-2*k)**2 - n)) for k,v in w.items()}
    ceilings = [max(a+b*left, a+b) for a,b in lines.values()]
    ceilings.extend((b*c-d*a)/(b-d) for a,b in lines.values()
                    for c,d in lines.values() if b > 0 > d)
    z = min(ceilings)
    lo = max([left]+[(z-a)/b for a,b in lines.values() if b > 0])
    hi = min([Q(1)]+[(z-a)/b for a,b in lines.values() if b < 0])
    tight = {k for k,(a,b) in lines.items() if a+b*lo == z}
    return z, lo, hi, tight


def _positive_definite(b):
    # Sylvester's criterion on diag(b) + lambda * 11^t. The recurrence
    # handles zero entries without division by any coordinate.
    lam = (4 - sum(b)) / (len(b)-2)**2
    prod = det = Q(1)
    for x in b:
        det = x*det + lam*prod
        if det <= 0:
            return False
        prod *= x
    return True


def _unique_solution(coeffs):
    # Each row consists of all coefficients, followed by its right side.
    size = len(coeffs)
    a = [list(map(Q, row)) for row in coeffs]
    for j in range(size):
        i = next((i for i in range(j, size) if a[i][j]), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[j] = [u/a[j][j] for u in a[j]]
        for i in range(size):
            if i != j and a[i][j]:
                a[i] = [x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return tuple(row[-1] for row in a)


def _vertices(n, total, bounds):
    # A vertex has r maximal constant runs. Beside the total, r-1
    # independent tight prefix constraints determine their heights.
    cuts = sorted(bounds)
    for r in range(1, min(n, len(cuts)+1)+1):
        for ends in combinations(range(1, n), r-1):
            runs = list(zip((0,)+ends, ends+(n,)))

            def equation(k, h):
                return [max(0, min(j, k)-i) for i,j in runs]+[h]

            full = equation(n, total)
            for active in combinations(cuts, r-1):
                rows = [full]+[equation(k, bounds[k]) for k in active]
                vals = _unique_solution(rows)
                if vals is None or any(x >= y for x,y in zip(vals,vals[1:])):
                    continue
                b = tuple(x for x,(i,j) in zip(vals,runs) for _ in range(j-i))
                if all(sum(b[:k]) >= h for k,h in bounds.items()):
                    yield b


def _balanced(n, w, z, c):
    total = n*(1-c)
    # Pairwise Gram bounds imply b_1 >= -2 in the sorted chamber.
    bounds = {1: Q(-2)}
    zeros = n-1
    for k, v in w.items():
        t = n-2*k
        if k == 0 or t == 0:
            continue
        h = (z/v - t*t + (t-1)*total)/(2*t)
        bounds[k] = max(bounds.get(k, h), h)
        if h > 0:
            zeros = min(zeros, (k*total-n*h)//(total-h))
    assert 0 <= zeros < n
    b = (Q(0),)*zeros + (total/(n-zeros),)*(n-zeros)

    def answer(d, reason, point=None):
        return Answer(z, (c,c), d, reason, point)

    if total == 4 or (total < 4 and zeros >= 2):
        return answer(n-zeros + int(total < 4), "minimum support", b)
    if total < 4 and zeros == 0:
        return answer(n, "positive coordinates", b)
    if total > 4 and zeros >= 1:
        return answer(n-1, "segment to non-PD point", b)
    for vertex in _vertices(n, total, bounds):
        if not _positive_definite(vertex):
            return answer(n-1, "segment to non-PD point", vertex)
    return answer(n, "all vertices positive definite", (total/n,)*n)


def solve(n, weights):
    """Return the squared value, optimal correlation interval and least rank."""
    w = _normalize(n, weights)
    z, lo, hi, tight = _value(n, w)
    if hi == 1:
        return Answer(z, (lo,hi), 1, "collinear")
    if lo == Q(-1, n-1):
        return Answer(z, (lo,hi), n-1, "simplex")
    if lo < hi:
        return Answer(z, (lo,hi), n, "critical plateau")
    if n <= 3 or n % 2 or tight != {0, n//2}:
        return Answer(z, (lo,hi), n, "rigid interior")
    return _balanced(n, w, z, lo)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="Number of points")
    parser.add_argument("terms", nargs="+", help="Layer and weight, e.g. 0=1/16 5=1")
    args = parser.parse_args()
    data = {}
    for term in args.terms:
        layer, weight = term.split("=")
        if int(layer) in data:
            parser.error("Repeated layer")
        data[int(layer)] = Q(weight)
    result = solve(args.n, data)
    print("Squared value", result.value)
    print("Correlations", *result.interval)
    print("Minimum dimension", result.dimension)
    print("Reason", result.reason)
    if result.b:
        print("Segment endpoint" if "segment" in result.reason else "Coordinates",
              *result.b)
