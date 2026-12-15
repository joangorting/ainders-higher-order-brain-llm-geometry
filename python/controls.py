"""Full-support controls. All pass/fail comparisons use integers and fractions."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product,combinations
from math import prod
from verify import need,V,edges,metrics

def plus(X,Y):
    return X[0]+Y[0], X[1]+Y[1]
def times(q,X):
    a,b=q*X[0],q*X[1]
    return (a,b) if a<=b else (b,a)
def divpos(X,Y):
    need(0<=X[0]<=X[1] and 0<Y[0]<=Y[1],'division sign')
    return X[0]/Y[1],X[1]/Y[0]

@lru_cache(None)
def logbase(x):
    need(1<=x<=2,'log range')
    u=F(x-1,x+1)
    n=26
    lo=2*sum(u**j/j for j in range(1,2*n,2))
    hi=lo+2*u**(2*n+1)/((2*n+1)*(1-u*u))
    # Round outwards to keep subsequent denominators short.
    d=10**30
    return F(lo*d//1,d),F(-((-hi*d)//1),d)

@lru_cache(None)
def surprisal(x):
    need(0<x<=1,'positive mass')
    k=0
    while x<1:
        x*=2
        k+=1
    return plus(times(k,logbase(F(2))),times(-1,logbase(x)))

def marginal(law,inds):
    out=Counter()
    for word,w in law.items():
        out[tuple(word[i] for i in inds)]+=w
    return out
def entropy(law):
    out=0,0
    for p,n in Counter(law.values()).items():
        out=plus(out,times(n*p,surprisal(p)))
    return out
def omega(law):
    total=times(3,entropy(law))
    for k in V:
        total=plus(total,entropy(marginal(law,[k])))
        total=plus(total,times(-1,entropy(marginal(law,[i for i in V if i!=k]))))
    return total

def verify_exchangeable():
    p=F(1,256)
    words=list(product(range(2),repeat=5))
    ind={x:p**sum(x)*(1-p)**(5-sum(x)) for x in words}
    sparse={x:{0:(1-p)*(1-4*p),1:p*(1-p),5:p*p}.get(sum(x),F(0)) for x in words}
    need(sum(sparse.values())==sum(ind.values())==1,'binary total')
    need(all(marginal(sparse,e)==marginal(ind,e) for e in edges),'pair equality')
    need(sparse[(1,)*5]/ind[(1,)*5]>sparse[(0,)*5]/ind[(0,)*5]>0,'contrast proof')
    for role,alpha in [('lower',F(1705277346,10**10)),('upper',F(1705277347,10**10))]:
        law={x:(1-alpha)*ind[x]+alpha*sparse[x] for x in words}
        need(min(law.values())>0 and sum(law.values())==1,'mixture')
        need(prod(law[x] for x in words if sum(x)%2)>prod(law[x] for x in words if not sum(x)%2),'interaction')
        bounds=omega(law)
        need((bounds[1]<0 if role=='lower' else bounds[0]>0) and bounds[1]-bounds[0]<F(1,10**24),'Omega sign')
        print('lambda %.10f, Omega %+.12e nats (rounded), exact sign %s' %
              (float(alpha),float(bounds[0]),'-' if role=='lower' else '+'))
    print('Binary control: 32 states, all 10 pairs match the product table, both endpoint contrasts positive')
    return entropy({0:1-p,1:p})

def ring(extra):
    # Each link transmits a fair bit through an independent BSC(1/32).
    counts={x:prod(31 if x[i]%2==x[(i+1)%5]//2 else 1 for i in V)
            for x in product(range(4),repeat=5)}
    total=64**5
    need(sum(counts.values())==total and min(counts.values())==1,'ring mass')
    law={x:F(c,total) for x,c in counts.items()}
    for i in V:
        need(set(marginal(law,[i]).values())=={F(1,4)},'four bins')
    for i,j in edges:
        ij=marginal(law,[i,j])
        for (u,v),p in ij.items():
            if j-i==1: exp=F(31 if u%2==v//2 else 1,256)
            elif j-i==4: exp=F(31 if v%2==u//2 else 1,256)
            else: exp=F(1,16)
            need(p==exp,'edge marginal')
    # Collection of entropy coefficients in the basis log 2, log 31.
    terms=Counter()
    for inds,c in [(tuple(V),3)]+[((i,),1) for i in V]+[(q,-1) for q in combinations(V,4)]:
        for v in marginal(counts,inds).values():
            w=v
            for b in (2,31):
                while w%b==0:
                    w//=b
                    terms[b]-=c*v
            need(w==1,'prime support')
            terms[2]+=30*c*v
    need(terms[2]==terms[31]==0,'exact Omega')
    h=entropy({0:F(1,32),1:F(31,32)})
    l=logbase(F(2))
    # For adjacent and nonadjacent pairs the VI gap is 2*(log 2 - h).
    # All five nonadjacent edges form the longer tour. Its nearest rival
    # replaces two such edges by adjacent edges.
    gap=times(4,plus(l,times(-1,h)))
    need(gap[0]>0,'long edge')
    for n,z,lb,ub in [(4,(0,0),15987553,15987554),(8,extra,15698123,15698124)]:
        score=divpos(gap,times(5,plus(times(4,l),times(2,z))))
        need(F(lb,10**8)<score[0]<=score[1]<F(ub,10**8),'score')
        need(0<3-5*score[0] and (3-5*score[0])**2<5,'gold')
        print('%d symbols/site: %.8f < VI score < %.8f, above golden threshold' % (n,lb/1e8,ub/1e8))
    print('Ring: 1024 positive cells, uniform singletons, exact Omega coefficients (0,0)')
if __name__=='__main__':
    ring(verify_exchangeable())
