"""Compute the leading coefficients of a tree's edge-preservation polynomial."""

from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial, prod


def tree_adjacency(n, edges):
    if n < 1:
        raise ValueError("A tree must have at least one vertex")
    if len(edges) != n - 1:
        raise ValueError("A tree on n vertices must have n - 1 edges")
    adjacency = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError(f"Invalid edge: {(u, v)}")
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    if len(walk(adjacency, 0, set())) != n:
        raise ValueError("The graph is disconnected")
    return adjacency


def walk(adjacency, start, deleted):
    seen = {start}
    order = [start]
    for u in order:
        for v, edge in adjacency[u]:
            if edge not in deleted and v not in seen:
                seen.add(v)
                order.append(v)
    return order


def multiplicity_factor(keys):
    return prod(factorial(count) for count in Counter(keys).values())


class ForestTypes:
    """Intern rooted branch types across all forests of one input tree."""

    def __init__(self):
        self.rooted_ids = {}

    def rooted(self, adjacency, center, blocked, deleted):
        order = [(center, blocked)]
        for u, parent in order:
            order.extend((v, u) for v, edge in adjacency[u]
                         if v != parent and edge not in deleted)

        types = {}
        for u, parent in reversed(order):
            children = [types[v] for v, edge in adjacency[u]
                        if v != parent and edge not in deleted]
            shape = tuple(sorted(key for key, _ in children))
            if shape not in self.rooted_ids:
                self.rooted_ids[shape] = len(self.rooted_ids)
            types[u] = (self.rooted_ids[shape],
                        prod(aut for _, aut in children) * multiplicity_factor(shape))
        return types[center]

    def component(self, adjacency, vertices, deleted):
        degrees = {u: sum(edge not in deleted for _, edge in adjacency[u])
                   for u in vertices}
        leaves = [u for u in vertices if degrees[u] <= 1]
        remaining = len(vertices)
        while remaining > 2:
            remaining -= len(leaves)
            next_leaves = []
            for u in leaves:
                for v, edge in adjacency[u]:
                    if edge not in deleted:
                        degrees[v] -= 1
                        if degrees[v] == 1:
                            next_leaves.append(v)
            leaves = next_leaves
        if len(leaves) == 1:
            key, aut = self.rooted(adjacency, leaves[0], None, deleted)
            return (key,), aut
        a, b = leaves
        left, aut_left = self.rooted(adjacency, a, b, deleted)
        right, aut_right = self.rooted(adjacency, b, a, deleted)
        return tuple(sorted((left, right))), aut_left * aut_right * (1 + (left == right))

    def forest(self, adjacency, deleted):
        seen = set()
        components = []
        for vertex in range(len(adjacency)):
            if vertex not in seen:
                vertices = walk(adjacency, vertex, deleted)
                seen.update(vertices)
                components.append(self.component(adjacency, vertices, deleted))
        keys = tuple(sorted(key for key, _ in components))
        return keys, prod(aut for _, aut in components) * multiplicity_factor(keys)


def high_coefficients(n, edges, k):
    """Return the coefficients in degrees n-1, ..., n-1-k, in that order."""
    if not 0 <= k < n:
        raise ValueError("The depth k must lie between 0 and n-1")
    adjacency = tree_adjacency(n, list(edges))
    types = ForestTypes()
    m = n - 1
    coefficients = []
    for deleted_count in range(k + 1):
        counts = Counter()
        automorphisms = {}
        for deleted in combinations(range(m), deleted_count):
            key, aut = types.forest(adjacency, set(deleted))
            counts[key] += 1
            automorphisms[key] = aut
        moment = sum(count ** 2 * automorphisms[key] for key, count in counts.items())
        coefficients.append(moment - sum(comb(m - i, m - deleted_count) * coefficient
                                         for i, coefficient in enumerate(coefficients)))
    return coefficients


def unlabelled_trees(max_order):
    """Generate representatives by leaf extension and canonical deduplication."""
    types = ForestTypes()
    current = [()]
    for n in range(1, max_order + 1):
        yield n, current
        if n == max_order:
            break
        following = {}
        for tree in current:
            for u in range(n):
                extension = tree + ((u, n),)
                key, _ = types.forest(tree_adjacency(n + 1, extension), set())
                following.setdefault(key, extension)
        current = list(following.values())


def verify():
    known_counts = [1, 1, 1, 2, 3, 6, 11]
    for n, trees in unlabelled_trees(7):
        assert len(trees) == known_counts[n - 1]
        for tree in trees:
            expected = [0] * n
            edge_set = set(tree)
            for permutation in permutations(range(n)):
                preserved = sum(tuple(sorted((permutation[u], permutation[v]))) in edge_set
                                for u, v in tree)
                expected[n - 1 - preserved] += 1
            assert high_coefficients(n, tree, n - 1) == expected, (n, tree)
    n = 400
    assert high_coefficients(n, [(0, u) for u in range(1, n)], 1) == [factorial(n - 1), 0]
    assert high_coefficients(n, [(u, u + 1) for u in range(n - 1)], 1) == [2, 6 * n - 14]
    long_n = 2500
    assert high_coefficients(long_n, [(u, u + 1) for u in range(long_n - 1)], 0) == [2]
    print("Verified all 25 unlabelled trees through order seven and width-one bands for a 400-vertex star and path, and the leading term of a 2500-vertex path.")


def main():
    import argparse
    import json
    import sys

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="run independent permutation checks")
    args = parser.parse_args()
    if args.verify:
        verify()
    else:
        graph = json.load(sys.stdin)
        values = high_coefficients(graph["n"], graph["edges"], graph["k"])
        if hasattr(sys, "set_int_max_str_digits"):
            sys.set_int_max_str_digits(0)
        print(json.dumps({"top_degree": graph["n"] - 1, "coefficients": values}))


if __name__ == "__main__":
    main()