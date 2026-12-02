"""Exact joint distribution of edge counts and odd induced triples in labelled graphs."""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb


def frontier_counts(n):
    """Return {(edges, odd_triples): multiplicity} on n labelled vertices."""
    if n < 0:
        raise ValueError("the vertex count must be nonnegative")
    if n == 0:
        return Counter({(0, 0): 1})
    m = n - 1
    table = {(): Counter({(0, 0): 1})}
    for b in range(m):
        right_size = m - b - 1
        mask = (1 << right_size) - 1
        updated = defaultdict(Counter)
        for rows, polynomial in table.items():
            previous = tuple(row & 1 for row in rows)
            carry = tuple(row >> 1 for row in rows)
            one_count = sum(previous)
            for base_row in range(1 << right_size):
                # The parity of a triple a<b<c cancels the old flip x_a twice.
                odd = base_row.bit_count()
                for old_bit, remaining in zip(previous, carry):
                    odd += (remaining ^ base_row ^ (mask if old_bit else 0)).bit_count()
                for flip, edge_gain in ((0, one_count), (1, 1 + b - one_count)):
                    row = base_row ^ (mask if flip else 0)
                    # At the final vertex no crossing bits remain.
                    key = carry + (row,) if right_size else ()
                    output = updated[key]
                    for (edges, triples), multiplicity in polynomial.items():
                        output[edges + edge_gain, triples + odd] += multiplicity
        table = updated
    return table[()]


def gray_counts(n):
    """Independent enumeration on the original graph, toggling one edge at a time."""
    edges = list(combinations(range(n), 2))
    triples = list(combinations(range(n), 3))
    masks = [sum(1 << k for k, t in enumerate(triples) if i in t and j in t) for i, j in edges]
    graph = odd = 0
    result = Counter({(0, 0): 1})
    for step in range(1, 1 << len(edges)):
        changed = step & -step
        graph ^= changed
        odd ^= masks[changed.bit_length() - 1]
        result[graph.bit_count(), odd.bit_count()] += 1
    return result


def check_marginals(n, counts):
    edge_slots, triple_slots = comb(n, 2), comb(n, 3)
    edge_totals = Counter()
    for (edges, triples), ways in counts.items():
        edge_totals[edges] += ways
        assert counts[edge_slots - edges, triple_slots - triples] == ways
    assert edge_totals == Counter({e: comb(edge_slots, e) for e in range(edge_slots + 1)})
    assert sum(counts.values()) == 2**edge_slots


if __name__ == "__main__":
    for n in range(8):
        table = frontier_counts(n)
        assert table == gray_counts(n)
        check_marginals(n, table)
        print(f"n={n}, {len(table)} occupied cells, {sum(table.values())} graphs, full agreement")
    for n, occupied in ((8, 349), (9, 657)):
        table = frontier_counts(n)
        check_marginals(n, table)
        assert len(table) == occupied
        print(f"n={n}, {occupied} occupied cells, {sum(table.values())} graphs, marginals and symmetry pass")
