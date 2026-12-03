"""Produce rational primal and dual certificates. SciPy is used only to discover them."""
import sys,json,gzip
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from order_model import orders,linear_system,dot

def rat(x):return Q(float(x)).limit_denominator(10**7)
def svec(v):return [str(x) for x in v]
def make(events,n,k,s):
    rows=linear_system(events,n,k,s);dim=n+1
    A=np.array([a for a,b in rows]);b=np.array([b for a,b in rows])
    base=[0]*dim
    def lp(c,extra=()):
        ax=list(A);bx=list(b)
        for a,h in extra: ax.append(a);bx.append(float(h))
        return linprog(-np.array(c,float),A_ub=ax,b_ub=bx,bounds=[(None,None)]*dim)
    def dual(res,c,extended=rows):
        y=[rat(-x) for x in res.ineqlin.marginals]
        if any(l<0 for l in y) or any(sum(l*r[0][i] for l,r in zip(y,extended))!=c[i] for i in range(dim)):
            raise ValueError(("dual rounding",events,c,y))
        val=sum(l*r[1] for l,r in zip(y,extended))
        return val,[[i,str(l)] for i,l in enumerate(y) if l]
    def emit(res):
        v=[rat(x) for x in res.x]
        assert all(dot(a,v)<=b for a,b in rows)
        return v
    wc=base.copy();wc[-2]=1; neg=[-x for x in wc];zc=base.copy();zc[-1]=1
    lo=lp(neg)
    if not lo.success:
        assert lo.status==2
        co=linprog(np.zeros(len(b)),A_eq=np.vstack((A.T,b)),b_eq=[0]*dim+[-1],bounds=(0,None))
        assert co.success
        return {"empty":[[i,str(rat(x))] for i,x in enumerate(co.x) if rat(x)]}
    hi=lp(wc);assert hi.success
    lv,ly=dual(lo,neg);hv,hy=dual(hi,wc); lv=-lv
    def over(w):
        raw=lp(zc,[(wc,w),(neg,-w)]);assert raw.success
        v=emit(raw);assert v[-2]==w
        return v
    left,right=over(lv),over(hv)
    polys=[left]
    certs=[]
    if lv==hv:
        val,certificate=dual(lp(zc),zc)
        assert val==left[-1]
        return {"lo":ly,"hi":hy,"points":[svec(left)],"roof":[certificate]}
    def walk(l,r):
        slope=(r[-1]-l[-1])/(r[-2]-l[-2]); intercept=l[-1]-slope*l[-2]
        c=base.copy();c[-2]=-slope;c[-1]=1
        res=lp(c); assert res.success
        val,y=dual(res,c)
        if val==intercept:
            polys.append(r);certs.append(y);return
        p=emit(res)
        assert p[-1]-slope*p[-2]==val and val>intercept and l[-2]<p[-2]<r[-2]
        walk(l,p);walk(p,r)
    walk(left,right)
    return {"lo":ly,"hi":hy,"points":[svec(p) for p in polys],"roof":certs}
def main():
    n,k,s=map(int,sys.argv[1:4]);codes=orders(n); result=[]
    for events in codes:result.append(make(events,n,k,s))
    obj={"parameters":[n,k,s],"cells":result}
    with gzip.GzipFile(sys.argv[4],"wb",mtime=0) as stream:
        stream.write(json.dumps(obj,sort_keys=True,separators=(",",":")).encode())
    print("Generated",n,k,s,len(result),"order types")
if __name__=="__main__":main()
