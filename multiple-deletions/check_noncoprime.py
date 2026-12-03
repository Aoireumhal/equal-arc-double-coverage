"""Exact grid checks for the noncoprime branch and affine perturbations."""
from itertools import combinations, combinations_with_replacement
from math import gcd
from random import Random

from check_grid import masks_at_width, worst_score


def exhaust(n, k, cells, width):
    step = k + 2
    orbit_length = n // gcd(n, step)
    deficit = step * cells // n - width
    assert cells % n == 0 and deficit * n * orbit_length <= cells
    target = cells - 2 * deficit
    masks = masks_at_width(cells, width)
    survivors = list(combinations(range(n), n - k))
    total = tight = 0
    for rest in combinations_with_replacement(range(cells), n - 1):
        arcs = tuple(masks[start] for start in (0, *rest))
        score = worst_score(arcs, survivors, 2, cells, cutoff=target)
        assert score <= target
        total += 1
        tight += score == target
    assert tight > 0
    print(f"n={n}, k={k}, width={width}/{cells}: "
          f"{total:,} layouts, {tight:,} optimal, score={target}/{cells}")


def split_events_slope(starts, threshold, cells, velocities, retained):
    labels = range(len(starts))
    ends = [(start + threshold) % cells for start in starts]
    failure = 0
    for z in sorted(set(starts)):
        beginning = [velocities[i] for i in retained if starts[i] == z]
        ending = [velocities[i] - 1 for i in retained if ends[i] == z]
        steady = sum(0 < (z - starts[i]) % cells < threshold for i in retained)
        times = sorted(set(beginning + ending))
        for left, right in zip(times, times[1:]):
            cover = steady + sum(start <= left for start in beginning)
            cover += sum(left < stop for stop in ending)
            if cover < 2:
                failure += right - left
        assert sum(start == z for start in starts) == sum(end == z for end in ends)
        assert all(0 <= starts[i] < cells for i in labels)
    return failure


def check_affine(n, k, cells, profiles):
    g = gcd(n, k + 2)
    m = n // g
    threshold = (k + 2) * cells // n
    starts = [(i // g) * (cells // m) for i in range(n)]
    survivors = list(combinations(range(n), n - k))
    local = []
    for v in profiles:
        expected = max(split_events_slope(starts, threshold, cells, v, kept)
                       for kept in survivors)
        local.append(expected)
        for deficit in (1, 2):
            assert 2 * (max(abs(i) for i in v) + 2) * deficit < cells // m
            assert deficit * n * m <= cells
            masks = masks_at_width(cells, threshold - deficit)
            arcs = [masks[(start + deficit * speed) % cells]
                    for start, speed in zip(starts, v)]
            score = worst_score(arcs, survivors, 2, cells)
            assert score == cells - expected * deficit
    assert local[0] == (m if (k + 2) // g == 1 else 2)
    assert local[1] == 2
    print(f"n={n}, k={k}, {len(profiles)} directions at two widths: "
          f"fixed slope={local[0]}, interpolated slope={local[1]}, "
          f"observed slope range={min(local)}–{max(local)}")


if __name__ == "__main__":
    exhaust(6, 2, 18, 11)
    exhaust(8, 2, 16, 7)
    random = Random(20261202)
    for n, k in [(6, 2), (8, 2), (12, 2), (15, 4)]:
        g = gcd(n, k + 2)
        profiles = [[0] * n, [i % g for i in range(n)]]
        profiles.extend([random.choices(range(-5, 6), k=n) for _ in range(25)])
        check_affine(n, k, 360, profiles)
