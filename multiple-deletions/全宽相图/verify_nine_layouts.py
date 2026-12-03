#!/usr/bin/env python3
"""Exact checks for the explicit affine layouts and the t=3 transfers."""
from fractions import Fraction as Q
from itertools import accumulate, combinations, pairwise


def partition(starts, width):
    cuts = sorted({0, 1, *starts, *((x + width) % 1 for x in starts)})
    return [
        (b - a, {i for i, x in enumerate(starts) if ((a + b) / 2 - x) % 1 < width})
        for a, b in pairwise(cuts)
    ]


def failure(cells, deleted):
    return sum(length for length, active in cells if len(active - set(deleted)) < 2)


def worst(cells, n, deleted_count):
    return max(failure(cells, deleted) for deleted in combinations(range(n), deleted_count))


def comparable_endpoints(lo, hi, slopes, constants, denominator):
    def starts(w):
        gaps = [(m * w + c) / denominator for m, c in zip(slopes, constants)]
        assert sum(gaps) == 1 and min(gaps) >= 0
        return [0, *list(accumulate(gaps))[:-1]]

    left, right = starts(lo), starts(hi)
    middle = (lo + hi) / 2
    wraps = [int(x + middle) for x in starts(middle)]
    coordinates = [(Q(a), Q(b)) for a, b in zip(left, right)]
    coordinates += [(a + lo - r, b + hi - r) for a, b, r in zip(left, right, wraps)]
    coordinates += [(Q(1), Q(1))]
    assert all(0 <= a <= 1 and 0 <= b <= 1 for a, b in coordinates)
    assert all(a <= b for a, b in pairwise(y for _, y in sorted(coordinates)))
    return partition(left, lo), partition(right, hi)


def verify_nine():
    cases = [
        (Q(8, 27), Q(11, 35), (11, 14, 11, -24, 11, -5, -5, 11, -24),
         (-2, -1, -2, 9, -2, 4, 4, -2, 9), 17, (Q(20, 27), Q(27, 35))),
        (Q(11, 35), Q(17, 52), (-16, 20, 20, -16, -16, 19, -14, 19, -16),
         (7, -3, -3, 7, 7, -4, 9, -4, 7), 23, (Q(27, 35), Q(41, 52))),
    ]
    for lo, hi, slopes, constants, denominator, scores in cases:
        ends = comparable_endpoints(lo, hi, slopes, constants, denominator)
        for cells, score in zip(ends, scores):
            assert worst(cells, 9, 2) == failure(cells, {1, 2}) == 1 - score
        print(f"Nine arcs, [{lo}, {hi}]: fixed event order, all deletion endpoints checked")


def verify_transfer():
    lo, hi = Q(12, 29), Q(3, 7)
    ends = comparable_endpoints(lo, hi, (0, 6, 0, -5, 2, 2, -5),
                                (0, 0, 0, 4, 0, 0, 4), 8)
    for width, cells in zip((lo, hi), ends):
        assert worst(cells, 7, 0) == 0
        assert worst(cells, 7, 2) == 1 - 7 * width / 4
        if width == lo:
            assert worst(cells, 7, 1) == width / 3
        else:
            assert worst(cells, 7, 1) < width / 3
    cases = [
        (131, 10, 655, (0, 74, 89, 183, 185, 285, 287, 381, 409, 457, 531, 533, 653),
         Q(46, 655), Q(96, 655)),
        (132, 12, 143, (0, 26, 29, 48, 49, 79, 80, 99, 111, 119, 142),
         Q(1, 13), Q(24, 143)),
        (167, 15, 2171, (0, 390, 437, 726, 733, 1203, 1210, 1499, 1687, 1795, 2164),
         Q(181, 2171), Q(376, 2171)),
        (174, 19, 1218, (0, 29, 241, 270, 557, 586, 744, 902, 985),
         Q(43, 406), Q(131, 609)),
    ]
    for total, repeats, denominator, numerators, u1, u2 in cases:
        starts = [Q(x, denominator) for x in numerators]
        width = Q(3 * repeats, total)
        cells = partition(starts, width)
        assert len(starts) * repeats <= total
        assert [worst(cells, len(starts), k) for k in range(3)] == [0, u1, u2]
        assert max(2 * u1, u2) < 2 * width / 3
    print("Seven-arc and four exceptional transfer margins verified")


if __name__ == "__main__":
    verify_nine()
    verify_transfer()
