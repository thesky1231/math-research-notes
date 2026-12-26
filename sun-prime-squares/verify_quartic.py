"""Validate quartic.csv and recompute selected rows using Euler powers.

No third-party packages are needed. This is an independent audit of the
complete C run. Pass --full to recompute every row in Python as well.
"""
from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

LIMIT = 31**4


def is_prime(n: int) -> bool:
    return n >= 2 and all(n % i for i in range(2, math.isqrt(n)+1))


def direct(p: int) -> int:
    h, exponent = p // 2, p // 4
    last = min(128, h)
    # In the cyclic group of the prime field, two elements belong to the
    # same fourth-power coset exactly when these powers agree.
    groups: dict[int, bytearray] = {}
    for i in range(h + last + 1):
        a = (last - i) % p
        if not a:
            continue
        key = pow(a, exponent, p)
        if key not in groups:
            groups[key] = bytearray((h+last+8)//8)
        groups[key][i//8] |= 1 << (i % 8)
    if len(groups) != 4:
        raise ArithmeticError(f"Unexpected number of classes at p={p}")
    masks = {k: int.from_bytes(v, "little") for k, v in groups.items()}
    todo = {k: (1 << (h+1))-1 for k in groups}
    for d in range(last + 1):
        target = pow(math.comb(2*d, d), exponent, p)
        for k in todo:
            todo[k] &= ~(masks[k * target % p] >> (last - d))
        if not any(todo.values()):
            return d
    raise ArithmeticError(f"Class missing for p={p}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--csv", type=Path, default=Path(__file__).with_name("quartic.csv"))
    args = parser.parse_args()
    with args.csv.open("r", encoding="ascii", newline="") as src:
        rows = [(int(r["p"]), int(r["max_d"])) for r in csv.DictReader(src)]
    expected = [p for p in range(45, LIMIT, 4) if is_prime(p)]
    if [p for p, _ in rows] != expected:
        raise ArithmeticError("Prime list, order or multiplicity differs.")
    high = max(n for _, n in rows)
    peaks = [p for p, n in rows if n == high]
    total = 0
    for i, (p, n) in enumerate(rows):
        if not 3 <= n <= min(128, p//2):
            raise ArithmeticError(f"Unexpected bound at p={p}")
        if args.full or p < 2000 or i % 1250 == 0 or n == high or i == len(rows)-1:
            v = direct(p)
            if v != n:
                raise ArithmeticError(f"p={p} gave {v}, expected {n}")
            total += 1
    print(f"Checked the full list of {len(rows)} primes.")
    print(f"Recomputed {total} rows independently, including every maximum.")
    print(f"Maximum d was {high}, attained at {peaks}.")


if __name__ == "__main__":
    main()
