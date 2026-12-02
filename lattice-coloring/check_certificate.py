"""Cross-check the finite Lean certificate with direct enumeration of lattice triangles."""
from math import isqrt
from pathlib import Path
import re


def lean_values():
    source = (Path(__file__).parent / "LatticeColoring" / "Finite.lean").read_text(encoding="utf-8")
    match = re.search(r"private def classData : Array ℕ := #\[(.*?)\]", source, re.S)
    if match is None:
        raise ValueError("missing finite coloring table")
    return [int(x) for x in re.findall(r"\d+", match.group(1))]


def direct(limit):
    bins = [0] * (limit + 1)
    for n in range(1, limit + 1):
        radius = isqrt(n)
        vectors = [(x, isqrt(n - x*x)) for x in range(radius + 1)
                   if isqrt(n - x*x)**2 == n - x*x and isqrt(n - x*x) <= x]
        if not vectors:
            continue
        blocked = set()
        for x, y in vectors:
            # By reflecting or swapping axes, the longest side can join (0,0) to (x,y).
            # Both distances from a third vertex are strictly smaller than that side.
            for u in range(x - radius, radius + 1):
                for v in range(y - radius, radius + 1):
                    a = u*u + v*v
                    b = (x-u)**2 + (y-v)**2
                    if 0 < a < b < n and x*v != y*u and bins[a] == bins[b]:
                        blocked.add(bins[a])
        bins[n] = next((k for k in (1, 2, 3) if k not in blocked), 4)
    return bins


if __name__ == "__main__":
    expected = lean_values()
    computed = direct(len(expected) - 1)
    if expected != computed:
        raise ValueError("the enumerated bins disagree with the finite certificate")
    print(f"All {len(computed) - 1} positive indices agree, with bins 4 and above represented by 4.")
