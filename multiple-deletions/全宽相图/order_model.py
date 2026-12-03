"""Integer constraints for ordered endpoints of n equal arcs. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations
from functools import reduce

def canonical(events, n):
    variants = []
    for j, first in enumerate(events):
        if first<n:
            variants.append(tuple((x-first)%n+(n if x>=n else 0)
                                  for x in events[j:]+events[:j]))
    return min(variants)

def orders(n):
    keys=set()
    for more in combinations(range(1,2*n),n-1):
        starts={0,*more}
        for wrap in range(n):
            si,ei=0,(n-wrap)%n
            active=set(range(n-wrap,n))
            events=[]
            for j in range(2*n):
                if j in starts:
                    if si in active: break
                    active.add(si); events.append(si); si+=1
                else:
                    if ei not in active: break
                    active.remove(ei); events.append(n+ei); ei=(ei+1)%n
            else:
                keys.add(canonical(tuple(events),n))
    return sorted(keys)

def linear_system(events,n,k,s):
    # An affine function stores the n+1 coefficients of (x_1,...,x_{n-1},w,z), then its constant.
    dim=n+1
    def unit(i):
        v=[0]*(dim+1);v[i]=1;return v
    zero=[0]*(dim+1)
    one=unit(dim); width=unit(n-1); score=unit(n)
    pos=[zero]+[unit(i) for i in range(n-1)]
    # The endpoints of exactly the last wrap labels precede their starts.
    active={i for i in range(n) if events.index(i)>events.index(n+i)}
    wrapped=active.copy()
    f=[]
    for e in events:
        i=e%n
        f.append(pos[i] if e<n else [a+b-(c if i in wrapped else 0)
                                      for a,b,c in zip(pos[i],width,one)])
    f.append(one)
    rows=[]
    def minus(a,b):return [x-y for x,y in zip(a,b)]
    def add(a,b):return [x+y for x,y in zip(a,b)]
    def nonnegative(g): rows.append((tuple(-x for x in g[:-1]),g[-1]))
    nonnegative(width);nonnegative(minus(one,width));nonnegative(score)
    deletions=[set(v) for v in combinations(range(n),k)]
    totals=[zero.copy() for v in deletions]
    for j,e in enumerate(events):
        if e<n: active.add(e)
        else: active.remove(e-n)
        delta=minus(f[j+1],f[j]);nonnegative(delta)
        for i,removed in enumerate(deletions):
            if len(active-removed)>=s:
                totals[i]=add(totals[i],delta)
    for t in totals: nonnegative(minus(t,score))
    return rows

def upper_envelope(lines):
    # Finite affine segments (l,r,a,b) with value a*w+b on [l,r].
    values={w for l,r,a,b in lines for w in (l,r)}
    for i,(l,r,a,b) in enumerate(lines):
        for ll,rr,aa,bb in lines[:i]:
            if a==aa:continue
            u=(bb-b)/(a-aa)
            if max(l,ll)<u<min(r,rr):values.add(u)
    work=[]
    for l,r in zip(sorted(values),sorted(values)[1:]):
        w=(l+r)/2
        active=[(a*w+b,a,b) for lo,hi,a,b in lines if lo<w<hi]
        assert active
        v,a,b=max(active)
        if work and work[-1][2:]==(a,b):work[-1]=(work[-1][0],r,a,b)
        else:work.append((l,r,a,b))
    return work

def dot(v,w):return sum(a*b for a,b in zip(v,w))
