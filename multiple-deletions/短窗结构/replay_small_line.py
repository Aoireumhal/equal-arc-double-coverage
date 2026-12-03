"""Independent standard-library replay of the short line-interval dual certificates."""
from fractions import Fraction as Q
from itertools import combinations, zip_longest
from pathlib import Path
import gzip
import json


def cells(n):
    for start_positions in combinations(range(1, 2*n), n-1):
        starts = {0, *start_positions}
        opened = closed = 0
        order = []
        for place in range(2*n):
            if place in starts:
                order.append((0, opened))
                opened += 1
            elif closed < opened:
                order.append((1, closed))
                closed += 1
            else:
                break
        if closed == n:
            yield order


def inequalities(n, order):
    # Rows encode x_left - x_right <= end_flag_right - end_flag_left.
    active = set()
    pieces = []
    rows = []
    for (k, i), (l, j) in zip(order, order[1:]):
        if k:
            active.remove(i)
        else:
            active.add(i)
        row = [0]*n
        if i:
            row[i-1] += 1
        if j:
            row[j-1] -= 1
        pieces.append(active.copy())
        rows.append((row, l-k))
    geometry = rows.copy()
    for i, j in combinations(range(n), 2):
        score = [0]*(n-1) + [1]
        limit = 0
        for active, (row, rhs) in zip(pieces, geometry):
            if len(active - {i, j}) >= 2:
                score = [x+y for x, y in zip(score, row)]
                limit += rhs
        rows.append((score, limit))
    return rows


def check(n, expected, certificates):
    count = infeasible = 0
    for order, certificate in zip_longest(cells(n), certificates):
        assert order is not None and certificate is not None
        kind, terms = certificate
        assert type(kind) is int and kind in (0, 1)
        rows = inequalities(n, order)
        total = [Q(0)]*n
        value = Q(0)
        seen = set()
        for index, num, den in terms:
            assert all(type(x) is int for x in (index, num, den))
            assert 0 <= index < len(rows) and index not in seen and num > 0 and den > 0
            seen.add(index)
            multiplier = Q(num, den)
            row, rhs = rows[index]
            total = [x + multiplier*y for x, y in zip(total, row)]
            value += multiplier*rhs
        assert total == [0]*(n-1) + [kind]
        assert value <= (expected if kind else -1)
        count += 1
        infeasible += not kind
    print(f"n={n}: {count:,} endpoint orders, {infeasible:,} infeasibility certificates, bound {expected}")


if __name__ == "__main__":
    source = Path(__file__).resolve().with_name("small-line-certificates.json.gz")
    with gzip.open(source, "rt") as stream:
        certificates = json.load(stream)
    assert set(certificates) == {"7", "8", "9"}
    for n, upper in ((7, Q(5, 3)), (8, Q(2)), (9, Q(5, 2))):
        check(n, upper, certificates[str(n)])
