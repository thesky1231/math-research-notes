"""Cross-check the residual circuit orbits under row permutations and global sign reversal."""
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path


def canon(L):
    # Different normalization from census.c. An ordered prefix of columns
    # induces a partition of the rows by earlier bits. Compare the number
    # of positive entries in each part. Explore all tied best extensions.
    def rec(P, U):
        if not U:
            return ()
        key = {x: tuple((p & x).bit_count() for p in P) for x in U}
        head = min(key.values())
        def extend(x):
            Q = tuple(q for p in P for q in (p & x, p & ~x) if q)
            return rec(Q, tuple(y for y in U if y != x))
        return (head,) + min(extend(x) for x in U if key[x] == head)
    return min(rec((1023,), L), rec((1023,), tuple(x^1023 for x in L)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    first, second = [
        {canon(tuple(d['masks'])) for d in json.loads(Path(f+'-certificates.json').read_text(encoding='ascii'))}
        for f in ('first', 'second')
    ]
    if first != second:
        raise ValueError((len(first-second),len(second-first)))
    print("Same residual circuit types in both passes:", len(first))
    print("By support size:", dict(sorted(Counter(map(len, first)).items())))
