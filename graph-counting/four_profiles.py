"""Exact distribution of the four induced triple types by frontier elimination."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product


def frontier_size(n, k):
    return k * (n - k)


def triple_distribution(n):
    """Return counts keyed by (edges, zero-, one-, two-, three-edge triples)."""
    layer = {0: Counter({(0, 0, 0, 0, 0): 1})}
    for k in range(n):
        width = n - k
        next_layer = defaultdict(Counter)
        for mask, histogram in layer.items():
            assert mask < 1 << frontier_size(n, k)
            # In each row the first bit is the edge to k. The remaining bits
            # are the old rows of the next frontier.
            rows = [(mask >> (i * width)) & ((1 << width) - 1) for i in range(k)]
            retained = sum((row >> 1) << (i * (width - 1))
                           for i, row in enumerate(rows))
            for new_row in range(1 << (width - 1)):
                added = [new_row.bit_count(), 0, 0, 0, 0]
                for row in rows:
                    incoming = row & 1
                    for j in range(width - 1):
                        between = (row >> (j + 1)) & 1
                        outgoing = (new_row >> j) & 1
                        added[1 + incoming + between + outgoing] += 1
                new_mask = retained | (new_row << (k * (width - 1)))
                target = next_layer[new_mask]
                for stats, count in histogram.items():
                    target[tuple(x + y for x, y in zip(stats, added))] += count
        layer = next_layer
    assert set(layer) == {0}
    return layer[0]


def exhaustive_distribution(n):
    vertices = range(n)
    pairs = tuple(combinations(vertices, 2))
    triples = tuple(tuple(combinations(triple, 2)) for triple in combinations(vertices, 3))
    result = Counter()
    for values in product((0, 1), repeat=len(pairs)):
        edges = dict(zip(pairs, values))
        stats = [sum(values), 0, 0, 0, 0]
        for triple in triples:
            stats[1 + sum(edges[edge] for edge in triple)] += 1
        result[tuple(stats)] += 1
    return result


def odd_distribution(stats):
    result = Counter()
    for (edges, _, one, _, three), count in stats.items():
        result[edges, one + three] += count
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, help="compute one complete table")
    parser.add_argument("--odd", action="store_true", help="print only (edges, odd triples)")
    args = parser.parse_args()
    if args.n is not None:
        if args.n < 0:
            parser.error("--n must be nonnegative")
        table = triple_distribution(args.n)
        if args.odd:
            table = odd_distribution(table)
        for stats, count in sorted(table.items()):
            print(*stats, count)
    else:
        from parity import frontier_counts

        for n in range(7):
            actual = triple_distribution(n)
            assert actual == exhaustive_distribution(n)
            assert odd_distribution(actual) == frontier_counts(n)
            print(f"n={n}: {len(actual)} nonzero triple profiles, {sum(actual.values())} graphs")
