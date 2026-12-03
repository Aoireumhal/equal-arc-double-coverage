"""Check every certificate with exact rational arithmetic and compute the global value."""
from fractions import Fraction as Q
import gzip,json,sys
from order_model import orders,linear_system,dot,upper_envelope

def verify(path):
    with gzip.open(path,"rt") as stream: data=json.load(stream)
    n,k,s=data["parameters"]; codes=orders(n);assert len(codes)==len(data["cells"])
    lines=set();points=[];witnesses=[]
    for order,cert in zip(codes,data["cells"]):
        rows=linear_system(order,n,k,s)
        def combine(record,target):
            lhs=[Q(0)]*(n+1);rhs=Q(0)
            for i,weight in record:
                y=Q(weight);assert 0<=i<len(rows) and y>0
                a,b=rows[i]
                for j in range(n+1):lhs[j]+=y*a[j]
                rhs+=y*b
            assert lhs==target
            return rhs
        zeros=[0]*(n+1); w=[0]*(n-1)+[1,0];z=[0]*n+[1]
        if "empty" in cert:
            assert combine(cert["empty"],zeros)<0;continue
        pts=[tuple(map(Q,p)) for p in cert["points"]]
        assert all(len(v)==n+1 and all(dot(a,v)<=b for a,b in rows) for v in pts)
        assert -combine(cert["lo"],[-x for x in w])==pts[0][-2]
        assert combine(cert["hi"],w)==pts[-1][-2]
        assert all(l[-2]<r[-2] for l,r in zip(pts,pts[1:]))
        assert len(cert["roof"])==max(1,len(pts)-1)
        if len(pts)==1:
            assert combine(cert["roof"][0],z)==pts[0][-1]
            points.append(pts[0][-2:]);continue
        for i,(l,r) in enumerate(zip(pts,pts[1:])):
            m=(r[-1]-l[-1])/(r[-2]-l[-2]); b=l[-1]-m*l[-2]
            assert combine(cert["roof"][i],[0]*(n-1)+[-m,1])==b
            lines.add((l[-2],r[-2],m,b))
            witnesses.append((l,r,m,b))
    env=upper_envelope(sorted(lines))
    assert env[0][0]==0 and env[-1][1]==1
    for (_,u,a,b),(v,_,c,d) in zip(env,env[1:]):
        assert u==v and a*u+b==c*v+d
    for w,h in points:assert any(l<=w<=r and h<=a*w+b for l,r,a,b in env)
    print("n, k, s =",n,k,s,"| verified order classes:",len(codes))
    for l,r,a,b in env:
        print(l,r,":",a,"* w +",b)
    return env
if __name__=="__main__":
    for path in sys.argv[1:]:verify(path)
