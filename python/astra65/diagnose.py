"""Descriptive lag diagnostic. Input integer trits per document and a positive reference Q4.
Avoid pairs across document boundaries. Never infer significance from this output alone.
"""
import numpy as np
from refit import U
from certify import need

def basis(q):
    q=np.asarray(q,dtype=float).reshape(-1)
    need(len(q)==243 and np.isfinite(q).all() and (q>0).all() and abs(q.sum()-1)<1e-10,'reference')
    a=U/q
    b=np.linalg.solve(np.linalg.cholesky(a@U.T),a)
    need(np.max(np.abs(b@q))<1e-8 and np.max(np.abs((b*q)@b.T-np.eye(32)))<1e-8,'conditioning')
    return b

def profile(documents,q,lags=(1,2,4,8,16,32,64,128)):
    """Return each lag, pair count, dot-product mean, within-document permutation mean
    and difference. Each eligible ordered forward pair gets weight one.
    """
    s=basis(q)
    need(all(type(h) is int and h>0 for h in lags),'lags')
    acc={h:[0,0.,0.] for h in lags}
    for doc in documents:
        d=np.asarray(doc)
        need(d.ndim==2 and d.shape[1]==5 and d.dtype.kind in 'iu' and
             (d>=0).all() and (d<3).all(),'trits')
        n=len(d)
        if n<2: continue
        z=s[:,d.astype(np.int64)@np.array([81,27,9,3,1])].T
        base=((z.sum(axis=0)**2).sum()-(z*z).sum())/(n*(n-1))
        for h,v in acc.items():
            if h<n:
                v[0]+=n-h
                v[1]+=(z[h:]*z[:-h]).sum()
                v[2]+=base*(n-h)
    return [(h,n,x/n,y/n,(x-y)/n) for h,(n,x,y) in acc.items() if n]

if __name__=='__main__':
    from experiment import sample,rng,cases,ranks,T,lag
    from certify import X
    q=np.ones(243)/243
    z=np.array(X)
    k=np.prod(3*(z[:,None,:]==z[None,:,:])-1,axis=2)
    need(np.max(np.abs(basis(q).T@basis(q)-k))<1e-11,'uniform')
    p=np.prod(np.array([.2,.3,.5])[z],axis=1)
    s=basis(p)
    r=U[4]*1e-4+U[7]*2e-5
    need(np.min(p+r)>0 and abs(np.sum((s@(p+r))**2)-np.sum(r*r/p))<1e-14,'Pearson')
    small=z[::19]
    perm=np.mean([s[:,i]@s[:,j] for i in range(0,243,19) for j in range(0,243,19) if i!=j])
    need(abs(profile([small],p)[0][3]-perm)<1e-12,'baseline')
    print('uniform and nonuniform checks passed')
    print('case seed permutation-centered lags 1 2 4 8 16 32 64 128')
    for mode,seed in cases:
        r=ranks(sample(mode,rng(seed)))
        a=profile([3*r//T],q)
        need(abs(a[0][2]*(T-1)-lag(r))<1.e-7,'lag')
        print(mode,seed,*('%.4f'%row[-1] for row in a))
