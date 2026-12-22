#!/usr/bin/env python3
"""Finite classical witnesses for the point ceiling (1/729) and four-site relaxation (1/243)."""
from itertools import product, combinations
from collections import Counter
import json
from fractions import Fraction


def check(g, k, weights):
    rows = [(0,) * i + g + (0,) * (k - 1 - i) for i in range(k)]
    words = {
        tuple(sum(a * b for a, b in zip(u, col)) % 3 for col in zip(*rows))
        for u in product(range(3), repeat=k)
    }
    if len(words) != 3 ** k or any(len(w) != 11 for w in words):
        raise ValueError("size")
    shells = Counter(sum(v != 0 for v in x) for x in words)
    if shells != weights:
        raise ValueError("weight distribution")
    tested = 0
    for J in combinations(range(11), k - 1):
        freqs = Counter(tuple(x[j] for j in J) for x in words)
        if len(freqs) != 3 ** (k - 1) or set(freqs.values()) != {3}:
            raise ValueError(J)
        tested += 1
    return dict(
        generator=g,
        words=len(words),
        strength=k - 1,
        projections=tested,
        multiplicity=3,
        shells=dict(sorted(shells.items())),
        point_mass=str(Fraction(1, len(words))),
    )


def main():
    a = check((1, 0, 2, 1, 2, 2), 6, {0: 1, 5: 132, 6: 132, 8: 330, 9: 110, 11: 24})
    b = check((1, 0, 1, 1, 2, 1, 1), 5, {0: 1, 6: 132, 9: 110})
    if not Fraction(b["point_mass"]) > Fraction(a["point_mass"]) == Fraction(1, 729) > Fraction(1, 730):
        raise ValueError("point bounds")
    print(json.dumps(dict(scope="classical distributions only", five=a, four=b), indent=2))


if __name__ == "__main__":
    main()
