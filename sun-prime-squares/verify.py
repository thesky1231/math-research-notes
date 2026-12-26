"""Reproduce the finite checks for the prime-square case of A232898.

Python 3.10+ and NumPy. All arithmetic is integral. Default operation reads
the checked-in CSV and checks it, without writing to the project.
"""
from __future__ import annotations

import argparse
import csv
import io
import math
from pathlib import Path

import numpy as np

DEFAULT_LIMIT = 100_000
HEAD = ("p", "threshold_D", "squares_D", "full_D", "missing_by_D_starting_at_1")


def primes(limit: int):
    """All primes up to and including the supplied bound."""
    for p in range(2, limit + 1):
        if all(p % q for q in range(2, math.isqrt(p) + 1)):
            yield p


def short_quotients(p: int) -> tuple[int, int, int, int, str]:
    """Accumulate every U_b/U_j with |b−j| ≤ D for successive D."""
    if (p - 1) ** 2 > np.iinfo(np.int64).max:
        raise OverflowError("The modulus is too large for 64-bit products.")
    h = p // 2
    inverses = [0, 1]
    for i in range(2, p):
        inverses.append((-(p // i) * inverses[p % i]) % p)
    inv = np.array(inverses, dtype=np.int64)
    ratios = (4 + 2 * inv[1:h]) % p
    if np.any(ratios == 0):
        raise ArithmeticError(f"Zero ratio for p={p}")
    # The zero index is marked to exclude it from the complement count.
    hit = np.zeros(p, dtype=np.bool_)
    hit[0] = hit[1] = True
    squares = np.zeros(p, dtype=np.bool_)
    squares[np.arange(1, h + 1, dtype=np.int64) ** 2 % p] = True
    step = ratios.copy()
    counts = []
    thin = sq = full = 0
    for d in range(1, h):
        # step[i] = U_(i+d) / U_i. The inverses give the negative differences.
        hit[step] = True
        hit[inv[step]] = True
        missing = p - int(np.count_nonzero(hit))
        counts.append(missing)
        if not thin and 4 * missing**2 + 5 < p:
            thin = d
        if not sq and not np.any(squares & ~hit):
            sq = d
        if missing == 0:
            full = d
            break
        step = (step[:-1] * ratios[d:]) % p
    if p < 250:
        # An independent exact-integer calculation of the same quotient sets.
        u = [(2 * i + 1) * math.comb(2 * i, i) % p for i in range(h)]
        seen = {1}
        for d, count in enumerate(counts, 1):
            seen |= {u[i+d] * pow(u[i], -1, p) % p for i in range(h-d)}
            seen |= {pow(z, -1, p) for z in seen}
            if count != p - 1 - len(seen):
                raise ArithmeticError(f"Independent quotient check failed for p={p}, D={d}")
    return p, thin, sq, full, " ".join(map(str, counts))


def check_witnesses(p: int) -> tuple[int, int, int]:
    """Check the four-digit construction using p-free factorial products."""
    n = p * p
    h = p // 2
    prefix = [1]
    for i in range(1, n + 1):
        prefix.append(prefix[-1] * (i if i % p else 1) % n)

    def factorial_unit(m: int) -> tuple[int, int]:
        valuation, unit = 0, 1
        while m:
            valuation += m // p
            unit = unit * prefix[m % n] * pow(prefix[-1], m // n, n) % n
            m //= p
        return valuation, unit

    def central(k: int) -> int:
        a, b = factorial_unit(2 * k)
        c, d = factorial_unit(k)
        return pow(p, a - 2*c, n) * b * pow(d, -2, n) % n

    for k in range(min(150, 2*n)):
        if central(k) != math.comb(2*k, k) % n:
            raise ArithmeticError(f"Factorial check failed for p={p}, k={k}")
    C = [math.comb(2*i, i) % p for i in range(h+1)]
    found, missed, largest = 0, 0, 0
    for x in range(p):
        for y in range(p):
            r = x + p*y
            if x > h:
                k = n * (p-1) + r
            else:
                for i in range(h+1):
                    A = C[x] * C[i] % p
                    den = (y-i+4*A) % p
                    if not den:
                        continue
                    t = (-2*A*pow(den, -1, p)) % p
                    if 0 < t and 2*t+1 < p:
                        k = p * (p * (p*t+p-t) + i) + x
                        break
                else:
                    missed += 1
                    continue
            if not (0 < k and 2*k <= n*n+6 and (central(k)+k) % n == r):
                raise ArithmeticError(f"Invalid witness for p={p}, x={x}, y={y}, k={k}")
            largest = max(largest, k)
            found += 1
    return found, missed, largest


def run(limit: int, write_path: Path | None) -> None:
    if limit < 43:
        raise ValueError("The quotient experiment starts at 43.")
    rows = [short_quotients(p) for p in primes(limit) if p >= 43]
    data = io.StringIO()
    writer = csv.writer(data, lineterminator="\n")
    writer.writerow(HEAD)
    writer.writerows(rows)
    if write_path:
        write_path.write_bytes(data.getvalue().encode("ascii"))
    elif limit == DEFAULT_LIMIT:
        original = Path(__file__).with_name("quotients.csv").read_text(encoding="ascii")
        if data.getvalue() != original:
            raise ArithmeticError("The recomputed data disagree with quotients.csv.")
        print("All CSV rows reproduced.")
    print(f"Quotients checked for {len(rows)} primes in [43,{limit}].")
    for i in range(1, 4):
        unreachable = [r[0] for r in rows if not r[i]]
        largest = max(r[i] for r in rows)
        first = next(r[0] for r in rows if r[i] == largest)
        print(f"{HEAD[i]} maximum {largest}, first at {first}, failures {len(unreachable)}.")
    total = 0
    failures = {}
    largest = 0
    for p in primes(257):
        if p == 2:
            continue
        found, missed, k = check_witnesses(p)
        total += found
        largest = max(largest, k)
        if missed:
            failures[p] = missed
    print(f"Independently verified {total} witnesses, largest k={largest}.")
    print(f"Pairs missed by the restricted construction: {failures}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", default=DEFAULT_LIMIT, type=int)
    parser.add_argument("--write-csv", type=Path, help="Write the recomputed data to this path.")
    args = parser.parse_args()
    run(args.limit, args.write_csv)
