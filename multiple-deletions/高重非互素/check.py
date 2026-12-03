"""Check the hypergeometric bound and exact circular grid scores."""
from itertools import combinations, combinations_with_replacement
from math import comb, gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_grid import masks_at_width, worst_score


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def hypergeometric():
    total = certified = 0
    for n in range(5, 37):
        for k in range(1, n - 3):
            for s in range(3, n - k):
                t = k + s
                den = comb(n, k)
                lhs = t * comb(t - 1, k)
                condition = lhs >= den
                for d in range(t):
                    numerator = sum(choose(d, j) * choose(n - d, k - j)
                                    for j in range(min(k, d - s) + 1))
                    if condition:
                        assert t * numerator <= d * den, (n, k, s, d)
                    if lhs == den and 1 <= d < t - 1:
                        assert t * numerator < d * den
                    if d == t - 1:
                        assert (t * numerator <= d * den) == condition
                total += 1
                certified += condition
    print(f"Hypergeometric bound: {total:,} triples, {certified:,} satisfy the criterion.")


def exact_grid(n, k, s, cells, width, expected, verify_structure=False):
    masks = masks_at_width(cells, width)
    retained = list(combinations(range(n), n - k))
    total = tight = 0
    for rest in combinations_with_replacement(range(cells), n - 1):
        starts = (0, *rest)
        score = worst_score(tuple(masks[start] for start in starts),
                            retained, s, cells, cutoff=expected)
        assert score <= expected
        if score == expected and verify_structure:
            distinct = sorted(set(starts))
            assert all(starts.count(i) == k+s for i in distinct)
            assert all(b - a >= width for a, b in
                       zip(distinct, (*distinct[1:], distinct[0] + cells)))
        total += 1
        tight += score == expected
    assert tight > 0
    print(f"n={n}, k={k}, s={s}, w={width}/{cells}: "
          f"{total:,} layouts, {tight:,} optimal, score={expected}/{cells}.")


def cluster_formula(n, k, s, cells, width, expected_cluster, expected_uniform):
    g = gcd(n, k + s)
    masks = masks_at_width(cells, width)
    retained = list(combinations(range(n), n - k))
    cluster = [masks[(j // g) * (g * cells // n)] for j in range(n)]
    uniform = [masks[j * cells // n] for j in range(n)]
    assert worst_score(cluster, retained, s, cells) == expected_cluster
    assert worst_score(uniform, retained, s, cells) == expected_uniform
    print(f"n={n}, k={k}, s={s}, w={width}/{cells}: "
          f"cluster={expected_cluster}/{cells}, uniform={expected_uniform}/{cells}.")


if __name__ == "__main__":
    hypergeometric()
    exact_grid(8, 1, 3, 8, 2, 4, verify_structure=True)
    exact_grid(8, 1, 3, 8, 3, 6, verify_structure=True)
    exact_grid(8, 1, 3, 8, 4, 8)
    cluster_formula(10, 2, 3, 20, 9, 18, 17)
    cluster_formula(12, 5, 3, 36, 23, 34, 33)
    cluster_formula(9, 3, 3, 27, 17, 24, 24)
    cluster_formula(15, 6, 4, 45, 29, 42, 41)
