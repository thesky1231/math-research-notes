"""Two fixed sixty-degree rotations on six equally spaced directions."""
from fractions import Fraction

# The entries are twice the cosine on this grid.
COS2 = (2, 1, -1, -2, -1, 1)


def harmonic(f):
    return tuple(sum(x * COS2[(j - k) % 6] for k, x in enumerate(f)) / 6
                 for j in range(6))


def update(f):
    g = tuple(max(f[j], f[j-1]) for j in range(6))
    return tuple(x-y for x, y in zip(g, harmonic(g)))


for raw, expected in [((12, 0, 6, 6, 6, 0), (5, 8, 9)),
                      ((11, 2, 2, 11, 2, 2), (5, 8, 11))]:
    f = tuple(map(Fraction, raw))
    if any(harmonic(f)):
        raise ValueError("Input was not centered")
    g = update(f)
    h = update(g)
    observed = tuple(sum(p)/6 for p in (f, g, h))
    if observed != expected:
        raise ValueError(observed)
    print(raw, "means", *(str(x) for x in observed))
