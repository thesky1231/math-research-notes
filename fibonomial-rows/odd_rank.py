#!/usr/bin/env python3
"""Exact search for the two-prime criterion in OddRank.md.

Run e.g. python -I odd_rank.py 100000
or       python -I odd_rank.py 100000 --list
Only the Python standard library is needed.
"""
from collections import Counter
from math import comb
import sys


def primes(limit):
    a = bytearray(b'\1') * (limit + 1)
    for p in range(2, limit + 1):
        if a[p]:
            yield p
            if p*p <= limit:
                a[p*p::p] = bytearray((limit-p*p)//p+1)


def factors(x):
    i = 2
    while i*i <= x:
        if x % i == 0:
            yield i
            while x % i == 0:
                x //= i
        i += 1
    if x > 1:
        yield x


def fib(n, p):
    if n == 0:
        return 0, 1
    x, y = fib(n//2, p)
    a, b = x*(2*y-x) % p, (x*x+y*y) % p
    return (b, (a+b) % p) if n % 2 else (a, b)


def rank(p):
    assert p % 4 == 1 and p % 5 in (2, 3)
    h = (p+1)//2
    for t in factors(h):
        while h % t == 0 and fib(h//t, p)[0] == 0:
            h //= t
    assert h > 1 and h % 2 and fib(h, p)[0] == 0
    assert all(fib(h//t, p)[0] != 0 for t in factors(h))
    return h


def power(pair, k, q, p):
    """Exponentiation in F_p[t]/(t^2-q), in the basis (1,t)."""
    a, b = pair
    r, s = 1, 0
    while k:
        if k & 1:
            r, s = (r*a+q*s*b) % p, (r*b+s*a) % p
        a, b = (a*a+q*b*b) % p, 2*a*b % p
        k //= 2
    return r, s


def test(p, h, e):
    """Enumerate one member of each inverse pair of x in Section 1."""
    assert (p-1) % (8*e) == 4*e
    u = next(a for a in range(2, p) if pow(a, (p-1)//2, p) == p-1)
    q = pow(u, (p-1)//(4*e), p)
    assert pow(q, 2*e, p) == p-1 and pow(q, (p-1)//2, p) == p-1
    # y0=t has order 8e.  All roots of y^(2e)=q^e are
    # t^(1+4j)=t*q^(2j), 0 <= j < 2e.  j+e sends y to -y.
    a, step = 1, q*q % p
    exponents = [(p+1)//t for t in factors(h)]
    for _ in range(e):
        z = a*a*q % p
        inv = pow(z-1, -1, p)
        x = ((z+1)*inv % p, -2*a*inv % p)
        assert (x[0]*x[0]-q*x[1]*x[1]) % p == 1 and x[1] != 0
        if any(power(x, k, q, p) == (1, 0) for k in exponents):
            return False
        a = a*step % p
    return True


def check_row(p, h, m):
    """Verify (2) independently from the original integer coefficients."""
    n = 2*m
    L = n//h
    F = [0, 1]
    for _ in range(n):
        F.append(F[-1]+F[-2])
    i = (-1)**(m-1+(h-1)//2) * F[h+1] % p
    assert i*i % p == p-1
    c = 1
    for k in range(n+1):
        if k:
            c, rem = divmod(c*F[n-k+1], F[k])
            assert rem == 0
        j, r = divmod(k, h)
        predicted = 0 if r else comb(L, j)*(i if j % 2 else 1)
        assert (c-predicted) % p == 0, (p, h, m, k)


def run(limit, show):
    examples = []
    checked = 0
    for p in primes(limit):
        if p % 4 != 1 or p % 5 not in (2, 3):
            continue
        h = rank(p)
        e = ((p-1) & -(p-1))//4
        m = h*e
        if h <= 155:
            for j in range(1, 311//h + 1):
                check_row(p, h, j*h)
                checked += 1
        good = test(p, h, e)
        if h == (p+1)//2 and list(factors(h)) == [h]:
            assert good
        if good:
            examples.append((m, p, h, e))
    rows = sorted(set(m for m, p, h, e in examples))
    if show:
        print('m p h e')
        for t in sorted(examples):
            print(*t)
    print('Prime bound:', limit)
    print('Direct coefficient checks of identity (2):', checked)
    print('Successful primes:', len(examples))
    print('Distinct certified even rows:', len(rows))
    print('Among these, multiples of six:', sum(m % 3 == 0 for m in rows))
    print('Counts by v_2(m):', sorted(Counter((m & -m).bit_length()-1 for m in rows).items()))
    if rows:
        print('Largest certified degree:', 2*max(rows))
        print('First examples (m, p, h, e):', sorted(examples)[:20])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 100000, '--list' in sys.argv[1:])
