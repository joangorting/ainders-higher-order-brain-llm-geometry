"""Finite integer checks of archived binary64 table and diagnostic counterfactuals."""
from itertools import product, permutations
from array63 import load
from certify import X, B, dyadic, need as require
gap,_=load()
perms=list(permutations(range(5)))
D=max(x.as_integer_ratio()[1] for x in gap)
v=dyadic(gap)
orig=dict(zip(X,v))
# The cyclic mean has denominator 5D. No floating tolerances in the rank checks.
g={x:sum(orig[x[k:]+x[:k]] for k in range(5)) for x in X}
delta=max(abs(5*orig[x]-g[x]) for x in X)
require(0<delta*10**15<5*D*5,'symmetry defect')
print('max |g-cyclic mean| = %d / %d < 5e-15'%(delta,5*D))
def col(b):
    return [(x,(-1)**x.count(2)) for x in product(*[(i,2) for i in b])]
cols=[col(b) for b in B]
def row(f):
    return [sum(c*f(x) for x,c in C) for C in cols]
def permrow(t,p):
    return row(lambda x:t[tuple(x[i] for i in p)])
# Exact fraction-free elimination over Z. Modular elimination also proves full row rank.
def rank(M,prime=0):
    from math import gcd
    piv={}
    for z in M:
        a=list(z)
        for k in range(len(a)):
            if prime: a[k]%=prime
            if a[k]==0: continue
            if k not in piv:
                piv[k]=a
                break
            b=piv[k]
            if prime:
                q=(a[k]*pow(b[k],-1,prime))%prime
                a=[(x-q*y)%prime for x,y in zip(a,b)]
            else:
                h=gcd(a[k],b[k])
                u,v=b[k]//h,a[k]//h
                a=[u*x-v*y for x,y in zip(a,b)]
                h=gcd(*a)
                if h: a=[x//h for x in a]
    return len(piv)
A={p:permrow(g,p) for p in perms}
M=[permrow(orig,p) for p in perms]
def complement(p):
    return tuple(p[i] for i in (0,2,4,1,3))
identity=tuple(range(5))
S=[x+y for x,y in zip(A[identity],A[complement(identity)])]
require(all([x+y for x,y in zip(A[p],A[complement(p)])]==S for p in perms),'complement')
reps=[(0,1)+p for p in permutations((2,3,4))]
sgn=[1,-1,-1,1,1,-1]
require(all(sum(c*A[p][i] for c,p in zip(sgn,reps))==0 for i in range(32)),'alternation')
C=[[2*x-y for x,y in zip(r,S)] for r in A.values()]
ranks=[rank(A.values()),rank(C),rank(M)]
print('exact ranks (cyclic mean, centered orbit, literal saved floats)',*ranks)
require(ranks[:2]==[6,5] and ranks[2]>6,'unexpected rank')
recode=[row(lambda x:g[tuple((a+j)%3 for a,j in zip(x,b))]) for b in B]
require(rank(recode,1000000007)==32 and rank(recode)==32,'recode not invertible')
print('32 independent local +0/+1 symbol-shift probes, rank 32 over Q and mod 1000000007')
def wfunc(x):
    return int((sum(x)+x[0])%3==0)-int((sum(x)+x[1])%3==0)
w=dict((x,wfunc(x)) for x in X)
def proper(t):
    return all(sum(t[x[:i]+(k,)+x[i+1:]] for k in range(3))==0 for i in range(5) for x in X if x[i]==0)
require(proper(w) and list(w.values()).count(-1)==list(w.values()).count(1)==54,'margins or mass')
def blind(t):
    return all(sum(t[x]*g[tuple(x[i] for i in p)] for x in X)==0 for p in perms)
require(blind(w),'not invisible')
# Universal check independent of g. All 120 reorderings sum to zero on every necklace.
for p in perms:
    for x in X:
        require(sum(w[tuple(x[(i+j)%5] for i in p)] for j in range(5))==0,'necklace')
bad=w.copy()
bad[X[0]]+=1
bad[X[1]]-=1
require(not proper(bad),'mass-preserving marginal corruption')
require(proper(dict.fromkeys(X,0)|dict(cols[0])) and not blind(dict.fromkeys(X,0)|dict(cols[0])),'visible interaction')
require(rank(recode[:-1]+[recode[0]],1000000007)==31,'duplicated shift')
bad2=dict(g)
bad2[0,0,1,2,1]+=5*D
require(rank([permrow(bad2,p) for p in perms],1000000007)>6,'broken symmetry')
print('54 plus, 54 minus, 135 unchanged. All cuts and all 120 x 243 orbit sums zero. Four negative controls pass.')
