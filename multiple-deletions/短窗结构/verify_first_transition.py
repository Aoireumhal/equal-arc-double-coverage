"""Rational inequality checks and independent endpoint sweeps for the new periods."""
from fractions import Fraction as Q

from verify_period import sweep


def parameters(r, t):
    U = (5*r-1-(r+1-Q(2,r+1))*t)/(r-Q(3,2)+Q(2,r+1))
    h = 2*(t-U)/(r+1)
    a = t-h-Q(3,4)*U
    d = Q(3,2)*U-t+h
    c = t-U/2
    return U,h,a,d,c


def margins(r,t):
    U,h,a,d,c = parameters(r,t)
    return [U,t-U,a,d-a,1-d,t-a-d,t-a-c,t-2*a,U+a-d-c]


def layout(r,t):
    U,h,a,d,c = parameters(r,t)
    sequence = [g for j in range(r) for g in (a,d+j*h,c-j*h,a,d)][:-1]
    assert len(sequence) == sum(sequence) == 5*r-1
    return sequence,U


def check(r,t,repetitions):
    assert min(margins(r,t)) > 0
    gaps,U = layout(r,t)
    assert U < 5-t
    single,pairs = sweep(gaps*repetitions,t)
    assert 2*single <= U == max(pairs.values())
    print(f"r={r}, t={t}, n={len(gaps)*repetitions}: worst loss {U} < {5-t}")


if __name__ == "__main__":
    # Affine margins at both ends certify the entire 29-arc interval.
    for t in (Q(66,25),Q(8,3)):
        assert min(margins(6,t)) > 0
    for t in (Q(66,25),Q(53,20),Q(8,3)):
        for cycles in (1,2):
            check(6,t,cycles)
    for t in (Q(261,100),Q(21,8)):
        r=3
        while min(margins(r,t)) <= 0:
            r += 1
        check(r,t,1)
    # The large-period regimes near the new infimum are cheap to check locally.
    for t in (Q(2601,1000),Q(26001,10000)):
        r=3
        while min(margins(r,t)) <= 0:
            r *= 2
        gaps,U = layout(r,t)
        m=len(gaps)
        t_three=[sum(gaps[(i+j)%m] for j in range(3))-t for i in range(m)]
        E=[max(0,x) for x in t_three]
        e=[sum(gaps[(i+j)%m] for j in range(4))-t for i in range(m)]
        assert max(sum(gaps[(i+j)%m] for j in range(2)) for i in range(m)) <= t
        assert min(e) >= 0
        assert max(e[i-1]+e[i]-E[i] for i in range(m)) == U
        assert max(e[i-1]+E[i-2]+E[(i+1)%m] for i in range(m)) <= U
        assert max(2*(E[i-1]+E[i-2]) for i in range(m)) <= U
        assert U < 5-t
        print(f"r={r}, t={t}, n={m}: exact local geometry and loss {U} < {5-t}")
