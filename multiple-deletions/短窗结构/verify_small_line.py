#!/usr/bin/env python3
"""Generate rational dual certificates for 7, 8 and 9 equal line intervals.

SciPy discovers nonnegative multipliers. Every multiplier identity and
objective comparison is checked again using standard-library fractions.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import gzip
import json

import numpy as np
from scipy.optimize import linprog


def orderings(n, opens=0, closes=0, prefix=()):
    if closes == n:
        yield prefix
    else:
        if opens < n:
            yield from orderings(n, opens+1, closes, prefix+((0,opens),))
        if closes < opens:
            yield from orderings(n, opens, closes+1, prefix+((1,closes),))


def constraints(n, order, survivor_scores):
    # Coordinate zero is normalized away; the last column represents the score.
    coordinate = np.zeros((n,n),dtype=int)
    coordinate[1:,:n-1] = np.eye(n-1,dtype=int)
    active = 0
    a, b, masks = [], [], []
    for (kind,i),(next_kind,j) in zip(order,order[1:]):
        active ^= 1 << i
        a.append(coordinate[i]-coordinate[j])
        b.append(next_kind-kind)
        masks.append(active)
    a, b = np.array(a), np.array(b)
    indicators = survivor_scores[masks].T
    scores = indicators @ a
    scores[:,-1] += 1
    return np.vstack([a,scores]), np.r_[b,indicators @ b]


def exact_check(multipliers, a, b, target, upper):
    entries = [(i,Q(float(x)).limit_denominator(10**7)) for i,x in enumerate(multipliers) if x]
    assert all(x >= 0 for _,x in entries)
    for column,wanted in enumerate(target):
        assert sum(x*int(a[i,column]) for i,x in entries) == wanted
    assert sum(x*int(b[i]) for i,x in entries) <= upper
    return [[i, x.numerator, x.denominator] for i,x in entries if x]


def verify(n, upper):
    pairs = list(combinations(range(n),2))
    indicators = np.array([
        [(mask & ~((1<<i)|(1<<j))).bit_count() >= 2 for i,j in pairs]
        for mask in range(1<<n)
    ],dtype=int)
    goal = np.r_[np.zeros(n-1,dtype=int),1]
    count = infeasible = 0
    certificates = []
    for order in orderings(n):
        a,b = constraints(n,order,indicators)
        lp = linprog(-goal,A_ub=a,b_ub=b,bounds=[(None,None)]*n,method="highs")
        if lp.status == 2:
            separation=linprog(np.zeros(len(b)),A_eq=np.vstack([a.T,b]),
                b_eq=np.r_[np.zeros(n),-1],bounds=(0,None),method="highs")
            assert separation.success
            data = exact_check(separation.x,a,b,np.zeros(n,dtype=int),-1)
            certificates.append([0, data])
            infeasible += 1
        else:
            assert lp.success
            data = exact_check(-lp.ineqlin.marginals,a,b,goal,upper)
            certificates.append([1, data])
        count += 1
    print(f"n={n}: {count} endpoint orders, {infeasible} eliminated as infeasible, exact upper bound {upper}")
    return certificates


if __name__ == "__main__":
    result = {str(n): verify(n, upper) for n, upper in [(7,Q(5,3)), (8,Q(2)), (9,Q(5,2))]}
    target = Path(__file__).resolve().with_name("small-line-certificates.json.gz")
    with target.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as stream:
            stream.write(json.dumps(result, separators=(",", ":")).encode())
