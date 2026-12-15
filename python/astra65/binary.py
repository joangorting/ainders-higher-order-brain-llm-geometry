"""Five binary sites. Exact parity root bracketing and certified I5.
Integer weights in lexicographic cell order. delta is for Q4-P.
"""
from fractions import Fraction as Q
from math import prod
from certify import B, UNIT, entropy, need, surprise

parity=[(-1)**sum(s) for s in B]

def bracket2(p,bits=120):
    need(len(p)==32 and all(type(x) is int and x>=0 for x in p) and sum(p)>0,'binary data')
    need(type(bits) is int and bits>0,'bits')
    n=sum(p)
    u=1<<bits
    lo=-min(x for x,z in zip(p,parity) if z==1)*u
    hi=min(x for x,z in zip(p,parity) if z==-1)*u
    if lo==hi:
        need(lo==0,'singleton')
        return 0,0,Q(0),Q(0)
    for _ in range(bits):
        m=(lo+hi)//2
        e=prod(x*u+m for x,z in zip(p,parity) if z==1)
        o=prod(x*u-m for x,z in zip(p,parity) if z==-1)
        if e==o:
            lo=hi=m
            break
        if e<o:
            lo=m
        else:
            hi=m
    f=[2*u*x+(lo+hi)*z for x,z in zip(p,parity)]
    need(min(f)>0 and sum(f)==2*n*u,'interior')
    a,b=entropy(p)
    c,d=entropy(f)
    # H'(delta) = sum parity * surprise. Concavity bounds both half-intervals.
    logs=[surprise(x,2*n*u) for x in f]
    left=sum(l if z==1 else -h for z,(l,h) in zip(parity,logs))
    right=sum(h if z==1 else -l for z,(l,h) in zip(parity,logs))
    err= -((-max(abs(left),abs(right))*(hi-lo))//(2*n*u))
    lower,upper=max(0,c-b),d-a+err
    need(lower<=upper,'empty interval')
    return lower,upper,Q(lo,n*u),Q(hi,n*u)

def rank_bounds(observed,draws):
    """Closed intervals for a one-sided count with ties counted as exceedances."""
    l,h=observed[:2]
    need(l<=h and all(x[0]<=x[1] for x in draws),'endpoints')
    return (Q(1+sum(x[0]>=h for x in draws),1+len(draws)),
            Q(1+sum(x[1]>=l for x in draws),1+len(draws)))
