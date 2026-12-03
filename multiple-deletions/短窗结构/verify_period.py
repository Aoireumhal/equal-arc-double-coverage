"""Check periodic layouts by an exact independent sweep of arc endpoints."""
from fractions import Fraction as Q
from itertools import accumulate, combinations


def sweep(gaps, width):
    circumference = sum(gaps)
    assert all(gap >= 0 for gap in gaps) and 0 < width < circumference
    starts = list(accumulate([0, *gaps]))[:-1]
    endpoints = sorted({0, circumference, *starts, *((x + width) % circumference for x in starts)})
    cells = []
    for lo, hi in zip(endpoints, endpoints[1:]):
        midpoint = (Q(lo) + hi) / 2
        active = sum(1 << i for i, x in enumerate(starts) if (midpoint - x) % circumference < width)
        cells.append((hi - lo, active))
    assert all(active.bit_count() >= 2 for _, active in cells)
    shallow = [(length, active) for length, active in cells if active.bit_count() <= 3]
    def loss(labels):
        deletion = sum(1 << i for i in labels)
        return sum(length for length, active in shallow if (active & ~deletion).bit_count() < 2)
    single = max(loss((i,)) for i in range(len(gaps)))
    pairs = {pair: loss(pair) for pair in combinations(range(len(gaps)), 2)}
    return single, pairs


def check_family():
    total = 0
    for r in (3, 4, 5, 8, 10, 15, 21):
        cycle = [r-1, 0, r, 0] + [gap for j in range(1, r-1) for gap in (r-j, j)] + [1]
        assert sum(cycle) == r*r and len(cycle) == 2*r+1
        for repeat in (1, 2, 3):
            for eta in (-1, Q(-2, 3), 0, Q(1, 3), Q(2, 2*r+1), 1):
                single, pairs = sweep(cycle * repeat, 2*r-2+eta)
                target = 2-(2 if eta <= 0 else 1)*eta
                assert 2*single <= target and max(pairs.values()) == target
                total += 1
    print(f"Odd-period layouts: exact single and pair deletion checks in {total} cases")


def add(p, q):
    return p[0]+q[0], p[1]+q[1]


def evaluate(p, v):
    return p[0]+v*p[1]


def check_seven():
    # A pair is the constant and slope of an affine function of width v.
    branches = [
        (Q(8, 21), Q(4, 9), (Q(1, 2), Q(-5, 8)), (0, Q(1, 4)), (0, Q(3, 4)), (1, Q(-7, 4))),
        (Q(4, 9), Q(10, 21), (Q(2, 3), -1), (Q(-1, 3), 1), (Q(1, 3), 0), (Q(2, 3), -1)),
    ]
    for lo, hi, a, b, c, worst in branches:
        gaps = [(0, 0), a, b, b, a, (0, 0), c]
        starts = [(0, 0)]
        for gap in gaps[:-1]:
            starts.append(add(starts[-1], gap))
        # Include both possible real-line lifts of each right endpoint.
        events = [(0, 0), (1, 0)] + starts + [add(s, (shift, 1)) for s in starts for shift in (-1, 0)]
        cuts = {lo, hi}
        for (v0, v1), (q0, q1) in combinations(events, 2):
            if v1 != q1:
                crossing = Q(q0-v0, v1-q1)
                if lo < crossing < hi:
                    cuts.add(crossing)
        cuts = sorted(cuts)
        for v in [*cuts, *((p+q)/2 for p, q in zip(cuts, cuts[1:]))]:
            single, pairs = sweep([evaluate(g, v) for g in gaps], v)
            target = evaluate(worst, v)
            assert max(pairs.values()) == pairs[(2, 4)] == target
            assert 2*single <= target
        print(f"Seven-arc profile: {len(cuts)-1} affine endpoint cells on [{lo}, {hi}]")


if __name__ == "__main__":
    check_family()
    check_seven()
