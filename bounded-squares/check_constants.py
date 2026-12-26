#!/usr/bin/env python3
"""Rational checks for the signed-square cutoff, with standard Python 3.9+."""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm

if not __debug__:
    raise SystemExit("Run without -O. These certificates use assertions.")


def log_unit(x):
    """Enclose log(x) by summing 20 terms of 2 atanh((x-1)/(x+1))."""
    x = Q(x)
    assert 1 <= x <= 2
    u = (x-1)/(x+1)
    low = 2*sum(u**k / k for k in range(1, 41, 2))
    return low, low + 2*u**41/(41*(1-u*u))


TWO = log_unit(2)


def log_bounds(x):
    x = Q(x)
    assert x >= 1
    k = int(x).bit_length()-1
    a, b = log_unit(x / 2**k)
    return a + k*TWO[0], b + k*TWO[1]


def log_up(x):
    return log_bounds(x)[1]


def log_down(x):
    return log_bounds(x)[0]


def check_numerical_cutoff():
    unit = 10**18
    pi0 = Q("3.1415")
    def atan_part(x, terms):
        return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(terms))
    # Machin's identity with alternating upper and lower sums.
    assert pi0 < 16*atan_part(Q(1, 5), 6) - 4*atan_part(Q(1, 239), 3)
    assert 16*atan_part(Q(1, 5), 5) - 4*atan_part(Q(1, 239), 4) < Q(22,7)
    # H_m - log(m+1) increases to Euler's constant.
    gamma0 = Q(".577")
    assert Q(sum(unit // j for j in range(1, 4001)), unit) - log_up(4001) > gamma0
    C0 = 2*gamma0 + 2*log_down(8*pi0)
    assert 2 + 2*log_up(Q("4.1")) - C0 < -Q("2.77")
    assert Q(".69") < TWO[0] < TWO[1] < Q(".69315")
    # cosh(x) <= 1 + (x^2/2)/(1-x^2/12).
    assert 4*(1+Q(1,512)/(1-Q(1,256*12))) < Q("4.1")
    assert 1/(1-Q(".125")**2/12) < Q("1.003")  # B/h, h <= 1/4
    assert 1/(1-Q(".025")**2/12) < Q("1.001")  # B/h, h <= .05
    assert 1/(1-Q(".025")**2/20) < Q("1.001")  # 6 A_h / h^2
    assert 3*Q(".05")/2 < TWO[0]
    assert 1/(1-Q(".05")) < Q(6,5)
    # The discrepancy in a run of integers coprime to 15.
    residues = [j for j in range(1,16) if gcd(j,15)==1]
    drift = [15*i - 8*r for i,r in enumerate(residues)]
    assert len(residues) == 8 and max(drift)-min(drift) == 13
    # Elementary bound on psi(x) up to 100.
    prod = 1
    for j in range(1, 101):
        prod = lcm(prod, j)
        assert log_up(prod) <= Q("1.04")*j
    assert 2*TWO[1] < Q("1.4")
    # Small usable prime, z >= 68.
    assert Q(1, 2)/(1-Q(1, 24)) < Q(".54")
    assert log_up(Q("1.648")) < Q(1, 2)
    assert Q("1.30") + 3*log_up(Q(2648,648)) + Q(11,7) < C0 - Q(".4")
    L = Q("49.74")
    z = Q(68)
    assert L < log_down(4*10**21) and Q("1.9")*L**2 > z**2
    H = 2*log_up(z)
    assert z-1/z-H > Q(".875")*z
    assert Q(".27")*H+(z+1/z)/2 < Q(".65")*Q(".875")*z
    assert 2*(z-H/2) >= Q("1.8")*z
    assert log_down(Q("1.8")) > Q(".58") and 2/z < Q(".03")
    r3,r5,r7 = Q("16.7"),Q("5.5"),Q("3.36")
    assert min(r3**3,r5**5,r7**7) > z*z
    assert log_down(z)-Q("2.5")*TWO[1] > Q(7,5)
    assert r3+r5+(H/(2*TWO[0])-Q("2.5"))*r7 < Q(".51")*z
    assert Q(".726")**2*Q("1.9") > 1
    for x, beta, b, c in ((68, Q("1.04"), Q("4.83"), Q("2.05")),
                          (100, Q("1.4"), Q("6.50"), Q("2.47"))):
        assert 4*beta*(z+1)/(Q(".875")*z) < b
        assert (Q(".726")+2*beta*Q(".51"))/Q(".875") < c
        assert (Q(".274")*x-2*log_up(x)-Q(1,x)+Q(".4")
                > b+c*(log_up(x)-Q("1.55")))
        assert Q(".274") > (2+c)/x
    # Infinite tail n >= 10^21.
    Y = Q(6710000)
    assert log_up(Y*Q("3.801")*L*L) < L/2
    assert Q("15.7") < log_down(Y) and log_up(Y) < Q("15.73")
    assert 2590**2 < Y
    assert Q(".78")/Q("15.7") < Q(".05")
    assert Q(".78")*(1-Q("1.001")*Q(8,15)*Q(".7825")) > Q(".453")
    assert 2*Q("1.001")*Q(".05")+Q(".7825")/4 < Q(".30")
    assert (6*Q(28,15)*Q("1.9")*Q(".7825")
            + (7*(L/2+Q(".05"))+L+Q(".101"))/L**2) < Q("16.8")
    assert Q(".453")*2590/Q("15.73") > 74
    assert L+2*log_up(L/Q("1.56"))-Q("2.47")+Q("16.8")*L*L/2590 < 71
    assert 2*log_down(L/Q("1.56"))-Q("2.47") > 2
    assert (Q(1,2)-1/Q("15.7"))*(Q(1,2)-2/L) > 1/L
    # Floor of sqrt(n) in the lower bound for Y.
    assert Q(1,10**10) < 1 - Q("3.8")/Q("3.801")
    # Finite-range exclusion for Y >= 6 million.
    assert 15_000_000_000 == 2500*6_000_000
    assert 32_000_000_000**2 > 10**21
    assert log_up(4*10**21) < Q("49.8")
    h = Q(".05")
    assert log_up(32_000_000_000)+h < 25
    t = Q(2449)
    ell = Q("15.66")
    a = Q("1.001")*Q(8,15)*h*h
    assert t*t < 6_000_000 and 2 < 2*log_down(t)+h
    assert 2*log_up(t)+h < ell
    assert h > a*(25+2)
    assert (h-a*ell)*t > 71
    assert (Q("49.8")+2*log_up(20)-Q("2.77")+Q(".101")+25*h/4
            + (Q("49.8")+Q(".101")+(7+6*Q(28,15)*2500*h)*ell)/t) < 63
    print("Verified numerical inequalities for the analytic bounds.")


def check_computation_parameters():
    assert 2*log_up(4)-Q("2.77")+Q("2.006")/4 < Q(".505")
    assert 49+16+Q("2.006")/4+2*log_up(2500) < 82
    assert log_up(5_700_001)+Q(".25") < 16
    assert 2*log_up(30_000_000_000) < 49
    assert 9*5_700_000 < 7*9_000_000
    assert 2*7*19*1000 > 9*20*1065 and 9*19 < 2*7*20
    assert 2*1_000_000*1024 < 2**32
    assert 3*33334**3 + 4*10**10 < 2**64
    assert (4_900_000+50500+100_000)*10_000*1024+8_200_000*1024 + 2*1_600_000*2_000_000*1024 < 2**64
    # Reconstruct the coverage of the C loop independently.
    bands = ((256,300,1700,8), (300,400,1750,12), (400,500,1880,20),
             (500,700,1880,32), (700,1000,1880,42), (1000,1500,2500,34),
             (1500,2500,2500,45), (2500,4500,2500,55), (4500,15000,2500,65))
    primes = [n for n in range(3,2501,2) if all(n%j for j in range(2,isqrt(n)+1))]
    S = 256_000_000
    pairs = intervals = 0
    for low, high, P, step in bands:
        assert S == 1_000_000*low
        assert any(high <= cap and p <= P for cap,p in
                   ((300,1700),(400,1750),(1000,1880),(32570,2500)))
        while S < 1_000_000*high:
            U = min(1_000_000*high, S*(1000+step)//1000)
            assert S<U and 1000*U <= 1065*S
            for p in primes:
                if p<=P and 6_000_000*p>S:
                    a, b = 19*S, 20*p
                    lo, hi = (7*a)//(9*b), (9*a)//(7*b)
                    assert lo >= 2 and hi<=9_000_000 and 2*lo*p>U and hi*p<2*S
                    assert (U//lo) < 2**32 and (S+lo-1)//lo < 2**32
                    pairs += 1
            intervals += 1
            S = U
    assert S == 15_000_000_000
    assert 256_000_000**2 == 65_536_000_000_000_000
    print(f"Reconstructed {intervals} intervals with {pairs} prime and interval pairs.")
    print("Run prime_windows.c separately for the full weight comparisons.")


if __name__ == "__main__":
    check_numerical_cutoff()
    check_computation_parameters()
