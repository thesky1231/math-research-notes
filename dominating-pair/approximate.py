"""Approximate two dominating sets with an overlap penalty from a JSON graph."""

from fractions import Fraction



def round_pair(neighborhoods, weights, alpha):
    """Round feasible rational domination weights to a pair of dominating sets."""
    probabilities = []
    for x in weights:
        y = alpha * x
        p = y if y <= Fraction(1, 2) else min(1, y / 2 + Fraction(1, 4))
        q = max(0, 2 * p - 1)
        probabilities.append((1 - 2 * p + q, p - q, p - q, q))

    assigned = [None] * len(weights)

    def expectation():
        value = sum(
            sum(p * (outcome.bit_count() + (outcome == 3))
                for outcome, p in enumerate(probs))
            if fixed is None else fixed.bit_count() + (fixed == 3)
            for fixed, probs in zip(assigned, probabilities)
        )
        for closed in neighborhoods:
            for group in (1, 2):
                miss = 1
                for v in closed:
                    fixed = assigned[v]
                    if fixed is None:
                        miss *= sum(p for outcome, p in enumerate(probabilities[v])
                                    if not outcome & group)
                    elif fixed & group:
                        miss = 0
                        break
                value += 2 * miss
        return value

    initial = expectation()
    for v, probabilities_v in enumerate(probabilities):
        choices = []
        for outcome, probability in enumerate(probabilities_v):
            if probability:
                assigned[v] = outcome
                choices.append((expectation(), outcome))
        _, assigned[v] = min(choices)

    first, second = (
        {v for v, outcome in enumerate(assigned) if outcome & group}
        for group in (1, 2)
    )
    for selected in (first, second):
        selected.update([v for v, closed in enumerate(neighborhoods)
                        if selected.isdisjoint(closed)])
    assert all(not first.isdisjoint(closed) and not second.isdisjoint(closed)
               for closed in neighborhoods)
    assert len(first) + len(second) + len(first & second) <= initial
    return first, second


def closed_neighborhoods(n, edges):
    """Build closed neighborhoods on the vertices 0, ..., n-1."""
    if n < 0:
        raise ValueError("The vertex count must be nonnegative")
    neighborhoods = [{v} for v in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError(f"Invalid edge: {(u, v)}")
        neighborhoods[u].add(v)
        neighborhoods[v].add(u)
    return neighborhoods


def harmonic_parameter(neighborhoods):
    d = max(map(len, neighborhoods), default=0)
    return sum((Fraction(1, j) for j in range(1, 2 * d + 1)), Fraction(0))


def fractional_domination(neighborhoods):
    """Find exact optimum weights, checked against a dual certificate."""
    from sympy import Matrix
    from sympy.solvers.simplex import _simplex

    n = len(neighborhoods)
    if not n:
        return []
    incidence = [[int(v in closed) for v in range(n)] for closed in neighborhoods]
    transpose = list(map(list, zip(*incidence)))
    # The dual LP has the feasible all-zero start used by simplex.
    # Its dual multipliers are the primal fractional domination weights.
    _, dual, primal = _simplex(Matrix(transpose), Matrix([1] * n), Matrix([[-1] * n]))
    x = [Fraction(value) for value in primal]
    y = [Fraction(value) for value in dual]

    primal_feasible = (all(0 <= value <= 1 for value in x)
                       and all(sum(x[v] for v in closed) >= 1 for closed in neighborhoods))
    dual_feasible = (all(value >= 0 for value in y)
                     and all(sum(a * value for a, value in zip(row, y)) <= 1
                             for row in transpose))
    if not (primal_feasible and dual_feasible and sum(x) == sum(y)):
        raise RuntimeError("The LP backend did not supply matching feasible primal and dual solutions")
    return x


def approximate_pair(n, edges):
    """Return two dominating sets for a graph given by its size and edge list."""
    neighborhoods = closed_neighborhoods(n, edges)
    if not n:
        return set(), set()
    return round_pair(neighborhoods, fractional_domination(neighborhoods),
                      harmonic_parameter(neighborhoods))


def main():
    import argparse
    import json
    import sys

    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    graph = json.load(sys.stdin)
    first, second = approximate_pair(graph["n"], graph["edges"])
    json.dump({"first": sorted(first), "second": sorted(second),
               "cost": len(first) + len(second) + len(first & second)}, sys.stdout)
    print()


if __name__ == "__main__":
    main()