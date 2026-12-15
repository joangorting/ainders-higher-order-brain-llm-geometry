"""Integer bounds on fifth-order information for ternary tables.
The optimizer is untrusted. Inputs are integer weights, or call dyadic first.
The first two outputs are integers in units 2^-112 nats. No sampling error
is included. Table order is lexicographic on {0,1,2}^5.
"""
from math import prod
from fractions import Fraction as Q
from certify import X, I, B, UNIT, need, dyadic, entropy, surprise

def dot(a,b):
    return sum(u*v for u,v in zip(a,b))

phi=[[prod(((1,-2,1),(1,0,-1))[i][a] for i,a in zip(m,x)) for x in X] for m in B]
norm=[dot(u,u) for u in phi]
H=6**5
rows=list(zip(*phi))

def project(v):
    """Integer vector representing H times the orthogonal projection."""
    coeff=[(H//d)*dot(u,v) for u,d in zip(phi,norm)]
    return [dot(row,coeff) for row in rows]

def interaction(v):
    return all(sum(v[I[x[:j]+(a,)+x[j+1:]]] for a in range(3))==0
               for j in range(5) for x in X if x[j]==0)

def feasible(p,q):
    """Exact marginal repair of an arbitrary trial by projection."""
    need(len(p)==len(q)==243 and all(type(x) is int for x in [*p,*q]),'integer 3^5 weights')
    s,t=sum(p),sum(q)
    need(min(p)>=0 and min(q)>=0 and s>0 and t>0,'support')
    v=project([b*s-a*t for a,b in zip(p,q)])
    f=[a*(t*H)+u for a,u in zip(p,v)]
    need(min(f)>0,'infeasible repair')
    need(sum(f)==s*t*H and interaction(v),'bad marginal repair')
    return f,v

def lognorm2(f):
    """Upper bound on the squared norm of the top component of log F."""
    n=sum(f)
    lp=[surprise(w,n) for w in f]
    value=0
    for u,d in zip(phi,norm):
        lo=sum(a*(l if a>=0 else h) for a,(l,h) in zip(u,lp))
        hi=sum(a*(h if a>=0 else l) for a,(l,h) in zip(u,lp))
        value+=max(abs(lo),abs(hi))**2*(H//d)
    return Q(value,H*UNIT**2)

def bracket(p,q):
    f,v=feasible(p,q)
    z=lognorm2(f)
    a,b=entropy(p)
    c,d=entropy(f)
    # Regret <= z/64. Stability gives squared distance <= z/256.
    upper=d-a-((-z*UNIT)//64)
    lower=max(0,c-b)
    need(lower<=upper,'empty interval')
    return lower,upper,z/256,f,[-u for u in v]
