"""Deterministic small checks independent of archived data."""
from binary import B, parity, Q, bracket2, rank_bounds, prod
from certificate import X, I, need, UNIT, phi, bracket, dot
from certify import entropy, L, H
from itertools import permutations

def binary():
    # Entire four-margin fiber is a singleton if a zero occurs at both parities.
    need(bracket2([0,0]+[1]*30)==(0,0,0,0),'boundary')
    u=bracket2([1]*32)
    need(u[0]==0 and u[2:]==(0,0),'uniform')
    t=bracket2([1+v for v in parity])
    need(t[0]<=L<=H<=t[1] and t[2]==t[3]==-Q(1,32),'pure parity')
    # Exact Q4s. In the first half, multiply four-site factors; in the
    # second half, choose asymmetric t and check exact polynomial signs.
    for j in range(1,65):
        q=[prod(2+(sum((h+1)*v for h,v in enumerate(x) if h!=i)+i*j+j*j)%7
                for i in range(5)) for x in B]
        m=(j*31)%min(q)
        p=[u+m*v for u,v in zip(q,parity)]
        a,b,l,h=bracket2(p)
        e,f=entropy(q)
        g,k=entropy(p)
        need(l<=-Q(m,sum(p))<=h and max(a,e-k)<=min(b,f-g),'controlled Q4')
        z=[u+(j+3)*(x[0]+x[2]*x[3]) for u,x in zip(p,B)]
        a,b,l,h=bracket2(z)
        def polynomial(t):
            r=[Q(u,sum(z))+v*t for u,v in zip(z,parity)]
            need(min(r)>=0,'bracket positivity')
            return prod(u for u,v in zip(r,parity) if v==1)-prod(u for u,v in zip(r,parity) if v==-1)
        need(polynomial(l)<=0<=polynomial(h) and (b-a)*10**27<UNIT,'root bracket')
    for s in B:
        for p in permutations(range(5)):
            for x,v in zip(B,parity):
                need((-1)**sum(x[i]^j for i,j in zip(p,s))==v*(-1)**sum(s),'binary orbit')
    need(rank_bounds((4,6),[(0,1),(4,5),(6,7)])==(Q(1,2),Q(3,4)),'rank overlap')
    need(rank_bounds((4,4),[(4,4),(1,3)])==(Q(2,3),Q(2,3)),'ties')
    print('Binary: 64 controlled Q4 laws, 64 perturbed root brackets, 122880 orbit entries,')
    print('singleton fiber, uniform, pure parity, ambiguous rank and tie checks passed.')

def lift():
    # Balanced via global ternary rotations. Strong pair dependence allowed.
    for j in range(1,7):
        weights=[1+(j*sum((x[k]-x[(k+1)%5])%3 for k in range(5)))**2 for x in X]
        total=sum(weights)
        d=[1,2,3,4,5]
        mean=[Q(0)]*5
        cov=[[Q(0)]*5 for _ in range(5)]
        for x,m in zip(X,weights):
            p=Q(m,total)
            high=p*p/(4-3*p)
            for w,z in ((high,2/p-1),(p-high,Q(1,2))):
                y=[z*a*(b-1) for a,b in zip(d,x)]
                need(tuple(0 if t<-Q(a,4) else 2 if t>Q(a,4) else 1 for t,a in zip(y,d))==x,'bin')
                for i in range(5):
                    mean[i]+=w*y[i]
                    for k in range(5):
                        cov[i][k]+=w*y[i]*y[k]
        need(not any(mean) and all(cov[i][k]==(162*d[i]**2 if i==k else 0)
              for i in range(5) for k in range(5)),'lift moments')
    print('Ternary: six exact rational lifts, all 2916 atoms, means, thresholds and covariance checks passed.')

def controls():
    p=[1]*243
    for b in phi:
        y=[33+a for a in b]
        a,c,_,_,_=bracket(y,p)
        e,f=entropy(y)
        lo,hi=entropy(p)
        need(0<a<=hi-e and c>=lo-f,'known uniform fit')
        need(32*sum(z*z for z in b)<=sum(map(abs,b))**2,'spread')
    need(32*dot(phi[-1],phi[-1])==sum(map(abs,phi[-1]))**2,'sharp spread')
    need(sum(dot(b,phi[0])!=0 for b in phi)==1,'singular kernel')
    for q in ([10000]+[1]*242,[0]*243):
        try: bracket(p,q)
        except ValueError: continue
        raise RuntimeError('invalid trial accepted')
    print('32 controlled ternary directions, sharp spread equality, rank-one kernel and two invalid fits checked.')

if __name__=='__main__':
    binary()
    lift()
    controls()
