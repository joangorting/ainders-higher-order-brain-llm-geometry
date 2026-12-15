"""Finite-document e-value with exact marginal checks. All tables are integer weights.
Order is lexicographic on {0,1,2}^5. logs are in units of 2^-112.
Freeze the feature map, ternary cuts and R before seeing the independent test bags.
Never choose or omit bags in response to their observed contents.
"""
from math import lcm
from certify import need,UNIT,entropy,surprise,avg,X,I

def check(w):
    need(len(w)==243 and all(type(x) is int and x>=0 for x in w) and sum(w)>0,'weights')
    return sum(w)

def pool(bags):
    need(len(bags)>0,'empty test')
    n=[check(w) for w in bags]
    D=lcm(*n)
    return [sum(x*(D//d) for x,d in zip(col,n)) for col in zip(*bags)]

def logs(bags,r,f=None):
    """Integer interval for log E and upper bound for any fixed R given F.
    F must match the equal-bag average exactly. Default F=P is always safe but powerless.
    Replace failures to propose F with F=P. Never smooth the held-out tables.
    """
    p=pool(bags)
    if f is None: f=p
    d=check(f)
    t=check(r)
    need(min(r)>0,'predictor support')
    n=sum(p)
    v=[n*x-d*y for x,y in zip(f,p)]
    for j in range(5):
        for x in X:
            if x[j]==0:
                need(sum(v[I[x[:j]+(a,)+x[j+1:]]] for a in range(3))==0,'margin')
    l,h=entropy(f)
    a,b=avg(p,[surprise(x,t) for x in r])
    cap=h-entropy(p)[0]
    need(l-b<=h-a<=cap,'entropy')
    return tuple(len(bags)*z for z in (l-b,h-a,cap))

def reject_at_inverse(bags,r,f,inverse=20):
    need(type(inverse) is int and inverse>1,'threshold')
    return logs(bags,r,f)[0]>=surprise(1,inverse)[1]
