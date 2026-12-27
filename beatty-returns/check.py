"""Integer certificate for finite tests on the two return conditions in OEIS A346308.

Python 3.10 or later, standard library only. This is a finite calculation.
The argument justifying the cone sum is in README.md.
"""
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import gzip
import json

TARGETS = [
    (1, 1, 1, 1, 100),
    (3, 2, 2, 25, 470477),
    (4, 3, 3, 91, 378069871),
    (5, 3, 4, 395, 21812922084),
    (7, 4, 5, 4462, 102164992900353),
    (8, 5, 6, 174299, 82099213968430208),
    (9, 6, 7, 3036821, 65974466819635082183),
    (10, 7, 8, 15489573, 53016710657045507218542),
    (12, 8, 9, 306274211, 248313905006991324497068701),
    (13, 9, 10, 999006789, 199543658152894485602664895913),
    (14, 10, 11, 3657780265, 160352161945655600381204160322555),
]
# Each row is (n, a(n), d(n)).
EXAMPLES = [
    (113618062649113372595359009036, 278306279053899729793748296336, 0),
    (199543658152894485602678594127, 488780143882947932791640786237, -191),
    (160352161945655600381204146624339, 392780975918990455833032307130961, 642),
]
UNITS = [(3, 2, 0, 0), (7, 0, 4, 0), (5, 0, 0, 2)]


def witness(i, j, k, level):
    # Start with sqrt(6), using the basis 1, sqrt(2), sqrt(3), sqrt(6).
    v = [0, 0, 0, 1]
    for u, e in zip(UNITS, (i, j, k)):
        for _ in range(e):
            z = [0]*4
            for a, b in product(range(4), repeat=2):
                z[a ^ b] += v[a]*u[b]*(1, 2, 3, 6)[a & b]
            v = z
    assert [x % 2 for x in v] == [0, 0, 0, 1]
    t, b, c = (v[h]//2 for h in range(3))
    assert t > level > 0
    for d, m in [(2, b), (3, c)]:
        z = 12*level
        assert m >= 1 and d*(z*m-1)**2 < (z*t)**2 < d*(z*m+1)**2
    return t


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return (b*f-c*e, c*d-a*f, a*e-b*d)


def dot(x, y):
    return sum(u*v for u, v in zip(x, y))


def leaves(rays, splits):
    dual = [cross(rays[i-2], rays[i-1]) for i in range(3)]
    d = dot(rays[0], dual[0])
    assert d
    if abs(d) == 1:
        inverse = [[d*u for u in x] for x in dual]
        yield rays, d, inverse
        return
    # Coefficients are stored as the three signed child determinants.
    c = next(splits)
    assert len(c) == 3 and 0 < max(map(abs, c)) < abs(d)
    numerator = [dot(c, row) for row in zip(*rays)]
    assert all(x % d == 0 for x in numerator)
    w = tuple(x//d for x in numerator)
    assert gcd(*w) == 1
    for i in range(3):
        assert dot(dual[i], w) == c[i]
        if c[i]:
            yield from leaves(rays[:i] + [w] + rays[i+1:], splits)


def counts(arguments):
    Q = 1 << (8*(max(arguments)+2)**2).bit_length()
    p, r = (isqrt(Q*Q//d) for d in (2, 3))
    g = gcd(Q, p, r)
    start = [(Q//g, p//g, r//g), (0, 1, 0), (0, 0, 1)]
    path = Path(__file__).with_name('splits.json.gz')
    with gzip.open(path, 'rt', encoding='ascii') as f:
        splits = iter(json.load(f))
    B = 1 << 96
    lower = [0] * len(arguments)
    size = 0
    for rays, d, inverse in leaves(start, splits):
        # The test linear form is (1,1,1). No leaf ray is perpendicular to it.
        weights = [sum(row) for row in rays]
        denominator = 48*weights[0]*weights[1]*weights[2]
        assert denominator
        square = sum(x*x for x in weights)
        total = sum(weights)
        size += 1
        data = []
        for a, b, c in inverse:
            # Infinitesimal displacement (-eta, eta^2, eta^3).
            plus = int((-a or b or c) > 0)
            data.append((Q*a+p*b+r*c, p*b, r*c, Q-1+plus))
        for j, n in enumerate(arguments):
            acc = 0
            for s, u, v in product(range(2), repeat=3):
                y = -total
                for w, (k, h, l, z) in zip(weights, data):
                    y += 2*w*((s*n*k+u*h+v*l+z)//Q)
                term = y*(square-y*y)
                acc += -term if (s+u+v) % 2 else term
            lower[j] += (B*d*acc)//denominator
    assert next(splits, None) is None
    print(f'Checked {size} unimodular leaves')
    assert size < B
    answers = [(y+B-1)//B for y in lower]
    assert all(y <= n*B < y+size for y, n in zip(lower, answers))
    return answers


def main():
    if not __debug__:
        raise RuntimeError('Do not disable verification with -O.')
    args = [witness(i, j, k, L)-1 for i, j, k, L, _ in TARGETS]
    res = counts(args+[m for _, m, _ in EXAMPLES])
    print('L, t, C(t-1), floor(D(t-1))')
    for (_, _, _, L, want), n, got in zip(TARGETS, args, res):
        assert got == want
        # n/sqrt(6) is irrational at n>0.
        print(L, n+1, got, got-isqrt(n*n//6)-1, sep=', ')

    print('n, a(n), d(n)')
    for (n, m, d), got in zip(EXAMPLES, res[len(args):]):
        assert got == n-1
        assert all(isqrt(m*m//a) < isqrt((m+1)**2//a) for a in (2, 3))
        assert m - isqrt(6*n*n) == d
        print(n, m, d, sep=', ')


if __name__ == '__main__':
    main()
