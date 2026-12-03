"""Exact replay for the eight-arc interval from t=5/2 to t=8/3."""
from fractions import Fraction as Q
from itertools import zip_longest
from pathlib import Path
import gzip
import json
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "全宽相图"))
from order_model import orders, linear_system


def verify():
    n = 8
    width = [0]*(n-1)+[1,0]
    target = [0]*(n-1)+[-1,1]
    with gzip.open(here / "eight-intermediate.json.gz", "rt") as stream:
        certificates = json.load(stream)
    infeasible, feasible = 0, 0
    for order, entry in zip_longest(orders(n), certificates):
        assert order is not None and entry is not None
        rows = linear_system(order,n,2,2)
        rows.extend([(width,Q(1,3)),([-v for v in width],Q(-5,16))])
        kind,terms = entry
        assert type(kind) is int and kind in (0,1)
        lhs,value,seen = [Q(0)]*(n+1),Q(0),set()
        for j,a,b in terms:
            assert all(type(k) is int for k in (j,a,b))
            assert 0 <= j < len(rows) and j not in seen and a>0 and b>0
            seen.add(j)
            weight = Q(a,b)
            row,rhs = rows[j]
            lhs = [x+weight*y for x,y in zip(lhs,row)]
            value += weight*rhs
        if kind:
            assert lhs == target and value <= Q(3,8)
            feasible += 1
        else:
            assert not any(lhs) and value <= -1
            infeasible += 1
    assert feasible+infeasible == 3985
    print(f"8 arcs: {feasible:,} bounds and {infeasible:,} infeasibility certificates; optimum w+3/8.")


if __name__ == "__main__":
    verify()
