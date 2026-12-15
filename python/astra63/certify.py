"""A posteriori bounds on the five-way entropy increment. Stdlib only.
Input in lexicographic 3^5 order as integer weights. No optimization required.
Intervals are pairs of integers in units of 2^-112 nats."""
from itertools import product

UNIT=2**112
N=38
X=list(product(range(3),repeat=5))
I={x:i for i,x in enumerate(X)}
B=list(product(range(2),repeat=5))
columns=[[(I[x],(-1)**x.count(2)) for x in product(*[(i,2) for i in b])] for b in B]

def need(t,s):
    if not t: raise ValueError(s)
def dyadic(array):
    m=[float(x).as_integer_ratio() for x in array]
    d=max(y for _,y in m)
    return [x*(d//y) for x,y in m]

def logunit(a,b):
    # 1 <= a/b <= 2. Lower bounds from a truncated atanh series.
    need(b<=a<=2*b and b>0,'range')
    c=a-b
    d=a+b
    v=UNIT*c//d
    u,w=c*c,d*d
    total=0
    for j in range(1,2*N,2):
        total+=2*v//j
        v=v*u//w
    # Power truncation error < 9/8 units, add < 1 unit division error
    # per term. The remaining geometric tail is less than one unit.
    need(18*UNIT < 8*(2*N+1)*3**(2*N+1),'tail')
    return total,total+4*N+1
L,H=logunit(2,1)
def surprise(x,s):
    need(0<x<=s,'positive mass')
    k=s.bit_length()-x.bit_length()
    if (x<<k)>s: k-=1
    a,b=logunit(s,x<<k)
    return a+k*L,b+k*H
def avg(p,t):
    n=sum(p)
    return sum(x*a for x,(a,b) in zip(p,t))//n,-((-sum(x*b for x,(a,b) in zip(p,t)))//n)
def entropy(p):
    n=sum(p)
    return avg(p,[surprise(x,n) if x else (0,0) for x in p])
def margin(p,j):
    return [sum(x for x,z in zip(p,X) if z[j]==a) for a in range(3)]
def tc(p,hp):
    hs=[entropy(margin(p,j)) for j in range(5)]
    return sum(a for a,b in hs)-hp[1],sum(b for a,b in hs)-hp[0]
def certify(p,q):
    """Integer weights p (data), q (positive trial). Returns I5 interval, H(P), defect, feasibility."""
    need(len(p)==len(q)==243 and all(type(x) is int for x in [*p,*q]),'integer 3^5 weights')
    s,t=sum(p),sum(q)
    need(min(p)>=0 and min(q)>0 and s>0,'support')
    hp=entropy(p)
    lq=[surprise(x,t) for x in q]
    eps=0
    f=[t*x for x in p]
    for b,col in zip(B,columns):
        lo=hi=0
        diff=s*q[I[b]]-t*p[I[b]]
        for k,z in col:
            a,d=lq[k]
            lo+=a if z==1 else -d
            hi+=d if z==1 else -a
            f[k]+=z*diff
        eps=max(eps,hi,-lo)
    upper=avg(p,lq)[1]-hp[0]+2*eps
    feasible=min(f)>=0
    lower=max(0,entropy(f)[0]-hp[1]) if feasible else 0
    need(lower<=upper,'empty interval')
    return (lower,upper),hp,eps,feasible
