"""Check the Johnson layer formulas against every affine breakpoint.

Run with Python 3.10 or later. This uses exact fractions and a fixed seed.
For every nonempty family of levels with 2 <= L <= 9, test all-one
multipliers and two samples of squared-score multipliers drawn from
{0,...,4} and {-4,...,4}, respectively.
"""

from fractions import Fraction as Q
from itertools import combinations
from random import Random


def verify(n, active, weights):
    left = Q(-1, n-1)
    lines = [(Q(n*w), Q(w*((n-2*s)**2-n))) for s, w in zip(active, weights)]
    heights = [max(a + left*b, a + b) for a, b in lines]
    heights += [(b*c - d*a)/(b-d) for a, b in lines for c, d in lines if b > 0 > d]
    target = min(heights)

    # Independent optimization over the endpoints and all pair intersections.
    args = [left, Q(1)]
    args += [(c-a)/(b-d) for (a,b), (c,d) in combinations(lines,2)
             if b != d and left < (c-a)/(b-d) < 1]

    def score(x):
        return min(a + b*x for a,b in lines)

    actual = max(map(score, args))
    if target != actual:
        raise AssertionError(("objective", n, active, weights, target, actual))

    lo = max([left] + [(target-a)/b for a,b in lines if b > 0])
    hi = min([Q(1)] + [(target-a)/b for a,b in lines if b < 0])
    if not (lo <= hi and score(lo) == score(hi) == target):
        raise AssertionError(("optimizer endpoints", n, active, weights, lo, hi))

    if all(w == 1 for w in weights):
        unweighted = max(n, min(Q(4*s*(n-s),n-1) for s in active),
                         min((n-2*s)**2 for s in active))
        if actual != unweighted:
            raise AssertionError(("unweighted", n, active, actual, unweighted))


def main():
    rng = Random(42)
    count = 0
    for n in range(2, 10):
        for size in range(1, n+2):
            for active in combinations(range(n+1), size):
                for w in ([1]*size, [rng.randrange(5) for _ in active],
                          [rng.randrange(-4,5) for _ in active]):
                    verify(n, active, w)
                    count += 1
    if count != 6096:
        raise AssertionError(count)
    print(f"Exact rational checks passed for {count:,} weighted and unweighted systems.")


if __name__ == "__main__":
    main()
