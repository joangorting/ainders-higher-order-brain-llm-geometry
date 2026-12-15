"""Cross-check counts by unregularized IPF, with a different solver and scoring formula."""
import numpy as np
from pathlib import Path
import sys
import hashlib

def require(test):
    if not test: raise RuntimeError('IPF check failed')

def project(a):
    p=a.reshape((len(a),)+(round(a.shape[1]**.2),)*5)/15872
    q=np.ones_like(p)/a.shape[1]
    margins=[p.sum(axis=i,keepdims=True) for i in range(1,6)]
    for it in range(100):
        for i,m in enumerate(margins,1):
            q*=m/q.sum(axis=i,keepdims=True)
        if max(np.max(np.abs(m-q.sum(axis=i,keepdims=True))) for i,m in enumerate(margins,1))<2e-15:
            break
    else: raise ArithmeticError('IPF budget exceeded')
    def s(x): return x.reshape(len(a),-1).sum(axis=1)
    kl=s(p*np.log(p/q))
    require(np.max(np.abs(kl-(s(p*np.log(p))-s(q*np.log(q)))))<1e-13)
    return kl

def audit(file):
    require(hashlib.sha256(file.read_bytes()).hexdigest()=='a3a9956e26576ba446dbaa869348b006ea62e0fc0f3995e581c31b4171782c46')
    C=np.fromfile(file,dtype='<u2').reshape(6493,275)
    rows=Path('certify.stdout').read_text().splitlines()[1:33]
    solves=0
    comparisons=0
    for k,data in [(3,C[:,:243]),(2,C[:,243:])]:
        # Check all marginal counts implied by 0-based ranks.
        shape=data.reshape((-1,)+(k,)*5)
        for ax in range(1,6):
            require(np.all(np.moveaxis(shape,ax,1).reshape(len(C),k,-1).sum(axis=-1)==
                           np.bincount(np.arange(15872)*k//15872)))
        v=np.concatenate([project(z) for z in np.array_split(data,32)])
        solves+=len(v)
        for line in rows:
            mode,s,K,null,y,mu,sd,z,r=line.split()
            if int(K)!=k: continue
            j={'memory':int(s)-65001,'iid':4,'signal':5}[mode]
            a,b,c=np.split(v[499+999*j:499+999*(j+1)],[1,500])
            u=float(a[0])
            draws={'memory':v[:499],'raw':b,'normal':c}[null]
            require(r==str(1+np.sum(draws>=u))+'/500')
            require(np.min(np.abs(u-draws))>1.e-13)
            for x1,x2 in [(u,y),(draws.mean(),mu),(draws.std(ddof=1),sd)]:
                require(abs(x1-float(x2))<=5.001e-11)
            require(abs((u-draws.mean())/draws.std(ddof=1)-float(z))<5.001e-5)
            comparisons+=1
    require(comparisons==32 and solves==12986)
    print('IPF checked all 12986 fits and 32 rank comparisons. All marginal errors below 2e-15.')
    print('KL and entropy increments agree within 1e-13. All displayed means, SDs and z values agree to rounding.')
audit(Path(sys.argv[1])/'counts.bin')
