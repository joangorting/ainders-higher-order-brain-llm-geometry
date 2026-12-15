"""Optional NumPy fallback for positive ternary data. Every return is certified.
p is a list of integer weights, e.g. dyadic(probs), in lexicographic order.
Keep all smoothing identical to the originating study.
"""
from certificate import bracket,phi,norm,need,dyadic,UNIT
import numpy as np
U=np.array(phi,dtype=float)/np.sqrt(np.array(norm))[:,None]

def refit(p,steps=250,atol=10**14):
    """Return (certified bracket result, iteration count). Width <= 1/atol nats."""
    need(len(p)==243 and min(p)>0 and all(type(a) is int for a in p),'positive integer input')
    total=sum(p)
    q=np.array([v/total for v in p],dtype=np.float64)
    need(np.isfinite(q).all() and (q>0).all(),'underflow')
    for it in range(steps+1):
        gradient=U@np.log(q)
        if np.max(abs(gradient))<1e-10 or it==steps:
            ans=bracket(p,dyadic(q))
            need((ans[1]-ans[0])*atol<=UNIT,'wide interval, do not report')
            return ans,it
        hessian=(U/q)@U.T
        step=np.linalg.solve(hessian,-gradient)@U
        q=q+step/max(1.,np.max(abs(step)/q)/.85)
        need(np.isfinite(q).all() and (q>0).all(),'bad step')
    raise ValueError('no certified fit')
