from fractions import Fraction
from itertools import combinations, product

from approximate import approximate_pair, closed_neighborhoods, harmonic_parameter


def verify():
    graphs = 0
    worst = 0
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for choices in product((False, True), repeat=len(pairs)):
            edges = [edge for edge, chosen in zip(pairs, choices) if chosen]
            neighborhoods = closed_neighborhoods(n, edges)
            first, second = approximate_pair(n, edges)
            assert all(not first.isdisjoint(closed) and not second.isdisjoint(closed)
                       for closed in neighborhoods)
            cost = len(first) + len(second) + len(first & second)

            closed_masks = [sum(1 << v for v in closed) for closed in neighborhoods]
            dominating = [mask for mask in range(1 << n)
                          if all(mask & closed for closed in closed_masks)]
            optimum = min(a.bit_count() + b.bit_count() + (a & b).bit_count()
                          for a, b in product(dominating, repeat=2))
            assert optimum <= cost <= (harmonic_parameter(neighborhoods) + 1) * optimum
            if optimum:
                worst = max(worst, Fraction(cost, optimum))
            graphs += 1
    print(f"Exact LP certificates and exact optimum checks passed on {graphs} labelled graphs.")
    print(f"Largest observed output-to-optimum ratio: {worst}")


if __name__ == "__main__":
    verify()