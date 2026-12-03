"""Exhaustive independent checks on exact circular grids.

Scores count cells via bit-parallel depth accumulation for the surviving labels.
"""
from itertools import combinations, combinations_with_replacement
from math import comb, gcd


def masks_at_width(cells, width):
    return [sum(1 << ((start + offset) % cells) for offset in range(width))
            for start in range(cells)]


def worst_score(arcs, survivors, depth, cells, cutoff=0):
    score = cells
    for remaining in survivors:
        at_least = [0] * depth
        for label in remaining:
            for j in range(depth - 1, 0, -1):
                at_least[j] |= at_least[j - 1] & arcs[label]
            at_least[0] |= arcs[label]
        score = min(score, at_least[-1].bit_count())
        if score < cutoff:
            break
    return score


def check(n, k, depth, cells, width):
    step = k + depth
    period = gcd(n, depth)
    q = next(q for q in range(1, n) if q * step % n == step - 1)
    deficit = step * cells // n - width
    assert cells % n == 0 and n > step and n - step + 1 >= period and gcd(n, step) == 1
    assert deficit >= 0 and n * (1 + q * (depth - 1)) * deficit <= cells
    target = cells - depth * deficit

    masks = masks_at_width(cells, width)
    survivors = list(combinations(range(n), n - k))
    layout_count = tight_count = 0
    for starts in combinations_with_replacement(range(cells), n - 1):
        layout_count += 1
        starts = (0, *starts)
        arcs = tuple(masks[start] for start in starts)
        score = worst_score(arcs, survivors, depth, cells, cutoff=target)
        errors = tuple(start - i * cells // n for i, start in enumerate(starts))
        predicted = all(
            errors[(i + period) % n] == errors[i]
            and errors[(i + step) % n] - errors[i] >= -deficit
            for i in range(n)
        )
        assert score <= target and (score == target) == predicted, (starts, score)
        tight_count += score == target
    assert tight_count > 0 and layout_count == comb(cells + n - 2, n - 1)
    print(f"n={n}, k={k}, depth={depth}, width={width}/{cells}: "
          f"{layout_count:,} layouts, {tight_count} optimal, score={target}/{cells}")


def check_periodic_profile(n, k, depth, cells, width, errors, expected):
    starts = [i * cells // n + errors[i % len(errors)] for i in range(n)]
    masks = masks_at_width(cells, width)
    arcs = [masks[start] for start in starts]
    score = worst_score(arcs, combinations(range(n), n - k), depth, cells)
    assert score == expected
    print(f"n={n}, k={k}, depth={depth}, width={width}/{cells}: "
          f"periodic profile {errors} has worst score {score}/{cells}")


if __name__ == "__main__":
    for case in [(5, 2, 2, 15, 11), (5, 2, 2, 15, 12),
                 (6, 3, 2, 18, 14), (6, 3, 2, 18, 15),
                 (7, 2, 3, 7, 5)]:
        check(*case)
    check_periodic_profile(15, 2, 5, 195, 90, [0, 1, 0, 1, 0], 190)
    check_periodic_profile(12, 5, 6, 132, 120, [0, 1, 2, 3, 4, 5], 120)
    check_periodic_profile(12, 5, 6, 132, 120, [0], 126)
