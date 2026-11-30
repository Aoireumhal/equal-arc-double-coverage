"""Replay the even-layout classification on rational grids, with integer arithmetic.

Usage: python3 check_even_layouts.py
Every reported length uses the same integer unit as the circle circumference.
The end-point computation does not use the gap tests or the loss identity.
"""
from fractions import Fraction
from itertools import accumulate, combinations_with_replacement
from math import gcd, lcm
from time import perf_counter


def deletion_lengths(starts, width, circle):
    """Remove one labelled arc at a time and integrate the remaining double hits."""
    boundaries = sorted({0, circle, *starts, *((s + width) % circle for s in starts)})
    cells = []
    for left, right in zip(boundaries, boundaries[1:]):
        # Half-open membership is constant on [left,right), including its left end.
        mask = sum(1 << j for j, s in enumerate(starts) if (left - s) % circle < width)
        cells.append((right - left, mask))
    return [
        sum(size for size, mask in cells if (mask & ~(1 << i)).bit_count() >= 2)
        for i in range(len(starts))
    ]


def optimal_times_n(n, w, circumference):
    """Continuous optimum in grid units, multiplied by n to avoid division."""
    if n == 2:
        return 0
    if n == 4 and 2 * w <= circumference:
        return n * w
    if n >= 6 and n * w <= 2 * circumference:
        return n * (n // 2 - 1) * w
    return min(n * circumference, (n - 6) * circumference + 2 * n * w)


def four_gaps_are_optimal(gaps, w, c):
    if 2 * w < c:
        return gaps.count(0) >= 2 or max(gaps) >= c - w
    if 2 * w == c:
        return True
    if 4 * w < 3 * c:
        return gaps[0] == gaps[2] and gaps[1] == gaps[3] and max(gaps) <= c - w
    return min(gaps) >= c - w


def four_merged_lengths(gaps, w, c):
    """An additional check of all four individual scores against three-gap lengths."""
    def term(g):
        return max(w - g, 0) - max(g - (c - w), 0)

    return [
        term(gaps[(i-1) % 4] + gaps[i]) + term(gaps[(i+1) % 4]) + term(gaps[(i+2) % 4])
        for i in range(4)
    ]


def six_geometry(g, w):
    """Test the singleton cells, four-hit exclusion, and alternating pair lengths."""
    no_single = all(min(w, g[i]) <= max(0, w - g[i-1]) for i in range(6))
    no_four = all(w <= g[i] + g[(i+1) % 6] + g[(i+2) % 6] for i in range(6))
    pairs = [
        max(0, min(w, g[i] + g[(i+1) % 6]) - max(g[i], w - g[i-1]))
        for i in range(6)
    ]
    return no_single and no_four and all(v == pairs[(i+2) % 6] for i, v in enumerate(pairs))


def six_cut_shapes(g, w):
    """Check all valid cuts, including a cut with zero uncovered length."""
    for k in range(6):
        if g[k-1] < w:
            continue
        u = [0, *accumulate(g[(k+j) % 6] for j in range(5))]
        paired = u[2] == u[3] and w <= u[2] and u[2] + w <= u[5]
        triples = u[2] == 0 and u[3] == u[5] and w <= u[5]
        bridge = 0 < u[2] < w and u[3] == w and u[5] == u[2] + w
        yield k, u[1] == 0 and u[4] == u[5] and (paired or triples or bridge)


def classify(g, w, c):
    n = len(g)
    if n == 2:
        return "two arcs, all layouts", True
    if w == 0:
        return "zero width, all layouts", True
    if n == 4:
        return "four-arc spacing test", four_gaps_are_optimal(g, w, c)
    two = [g[i] + g[(i+1) % n] for i in range(n)]
    three = [two[i] + g[(i+2) % n] for i in range(n)]
    if n * w == 3 * c:
        return "three-step boundary", all(t == w for t in three)
    if n * w > 3 * c:
        return "full coverage", max(three) <= w
    if n == 6:
        return "six-arc classification", six_geometry(g, w)
    if n * w < 2 * c:
        paired = all((v == 0 and g[(i+1) % n] >= w)
                     or (v >= w and g[(i+1) % n] == 0) for i, v in enumerate(g))
        return "short windows, repeated starts in pairs", paired
    if n * w == 2 * c:
        return "two-step boundary", all(t == w for t in two)
    alternating = all(t == three[(i+2) % n] for i, t in enumerate(three))
    return "alternating three-step spans", max(two) <= w <= min(three) and alternating


def verify(starts, w, c):
    n = len(starts)
    g = [b-a for a, b in zip(starts, (*starts[1:], starts[0]+c))]
    lengths = deletion_lengths(starts, w, c)
    target = optimal_times_n(n, w, c)
    branch, classified = classify(g, w, c)
    score = n * min(lengths)
    if score > target or (score == target) != classified:
        raise AssertionError((branch, starts, g, w, c, lengths, target, classified))
    if n == 4 and lengths != four_merged_lengths(g, w, c):
        raise AssertionError(("four individual deletion formulas", starts, w, c, lengths))
    if n == 6:
        at_bound = min(lengths) == 2*w
        if at_bound != six_geometry(g, w):
            raise AssertionError(("six arcs, equality with 2w", starts, w, c, lengths))
        if w:
            for cut, shape in six_cut_shapes(g, w):
                if shape != at_bound:
                    raise AssertionError(("six arcs, three cut families", cut, starts, w, c, lengths))
    if n >= 8 and gcd(n, 6) == 2 and 2*c <= n*w <= 3*c:
        gap_test = all(v == g[(i+2) % n] and n*v >= n*w-2*c for i, v in enumerate(g))
        if gap_test != (score == target):
            raise AssertionError(("coprime specialization", starts, w, c, lengths))
    return branch, classified, lengths


def grids():
    print("Starts may coincide. Rotation places one start at zero; every grid layout has a representative.")
    print("Widths include all grid widths, 2/n, 3/n and the midpoints of the intervening regimes in [0,1].")
    print("Different anchors can recur. An optimum is a layout-width pair that attains the continuous optimal value.")
    print("  n    grid d   layouts  widths  layout-width     optima")
    totals = [0, 0]
    tally = {}
    for n, d in ((2, 8), (4, 12), (6, 9), (6, 12), (8, 8), (8, 10), (10, 6), (12, 6)):
        thresholds = sorted(t for t in {Fraction(0), Fraction(1), Fraction(2,n), Fraction(3,n)}
                            if 0 <= t <= 1)
        widths = {Fraction(j, d) for j in range(d+1)} | set(thresholds)
        widths.update((a+b)/2 for a, b in zip(thresholds, thresholds[1:]))
        c = lcm(d, *(w.denominator for w in widths))
        scale = c // d
        integer_widths = sorted(int(w*c) for w in widths)
        accepted = count = 0
        for tail in combinations_with_replacement(range(d), n-1):
            starts = (0, *(j*scale for j in tail))
            count += 1
            for w in integer_widths:
                branch, ok, _ = verify(starts, w, c)
                accepted += ok
                tested, found = tally.get(branch, (0, 0))
                tally[branch] = tested+1, found+ok
        total = count * len(widths)
        print(f"{n:3d}{d:10d}{count:10d}{len(widths):8d}{total:13d}{accepted:11d}")
        totals[0] += total
        totals[1] += accepted
    print("By branch: tested / optimal")
    for branch, (tested, accepted) in tally.items():
        print(f"  {branch}  {tested} / {accepted}")
    print(f"Total: {totals[0]} tested, {totals[1]} optimal; no classification errors or scores above the bound.")


def near_optima():
    """Fine-grid candidates and one-unit displacements around the middle families."""
    layouts = [(96, (a, 24-a)*4) for a in range(25)]
    for a in range(7,14):
        for b in range(7,14):
            for z in range(7,14):
                delta = 60-2*(a+b+z)
                pattern = (a, b, z, a+delta, b-delta, z+delta)
                if min(pattern) >= 0:
                    layouts.append((120, pattern*2))
    seen = set()
    accepted = 0
    for c, g in layouts:
        n = len(g)
        perturbed = list(g)
        variants = [g]
        if g[1]:
            perturbed[0] += 1
            perturbed[1] -= 1
            variants.append(tuple(perturbed))
        for v in variants:
            starts = tuple([0, *accumulate(v[:-1])])
            for w in range(2*c//n, 3*c//n+1):
                key = c, starts, w
                if key in seen:
                    continue
                seen.add(key)
                _, ok, _ = verify(starts, w, c)
                accepted += ok
    print(f"Fine-grid middle regimes for n=8 and n=12 (including one-step perturbations): {len(seen)} tested; "
          f"{accepted} optimal, {len(seen)-accepted} suboptimal; both tests agree.")


def witnesses():
    examples = [
        ("n=6, three pairs", [0,3,0,3,0,4], 2, 10, Fraction(2,5)),
        ("n=6, four distinct starts", [0,1,3,1,0,5], 4, 10, Fraction(4,5)),
        ("n=6, two triples", [0,0,5,0,0,5], 4, 10, Fraction(4,5)),
        ("n=8, nonuniform period two", [1,3]*4, 5, 16, Fraction(7,8)),
        ("n=12, least spacing period six", [9,10,10,11,8,12]*2, 24, 120, Fraction(9,10)),
    ]
    print("Additional checks passed: four individual deletion formulas, six-arc equality with 2w and all admissible cuts, and the alternating spacing criterion when gcd(n,6)=2.")
    print("Selected rational witnesses and their individual deletion scores")
    for name, g, w, c, expected in examples:
        starts = [0, *accumulate(g[:-1])]
        _, ok, lengths = verify(starts, w, c)
        values = [Fraction(v,c) for v in lengths]
        if not ok or min(values) != expected or sum(g) != c:
            raise AssertionError((name, g, w, c, expected, values))
        print(f"  {name}, w={Fraction(w,c)}, gaps {g}/{c}, scores: {' '.join(map(str,values))}")


if __name__ == "__main__":
    started = perf_counter()
    grids()
    near_optima()
    witnesses()
    print(f"Elapsed: {perf_counter()-started:.2f} s. Python standard library only.")
