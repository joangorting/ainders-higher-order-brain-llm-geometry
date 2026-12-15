"""Small two-wire calibration. This computes a tag model, with no neural data."""
from fractions import Fraction as Q
import numpy as np

def flat(x, cut):
    return x.transpose(cut).reshape(4,4)

def check(b):
    if not b:
        raise ArithmeticError("N=2 branch model failed")

def main():
    p = np.array([2/3,1/3])
    i,j,k,l = np.indices((2,2,2,2))  # input order 1,2,3,4
    y = np.sqrt(p[i]*p[j])*(i==k)*(j==l)
    b = np.sqrt(p[i]*p[j])*(i==l)*(j==k)
    a = y-b
    for branch,cut in [(a,(0,1,2,3)),(b,(0,3,2,1))]:
        check(np.linalg.matrix_rank(flat(branch,cut))==1)
        vals=np.linalg.svd(flat(y,cut),compute_uv=False)
        check(abs((vals[:2]**2).sum()-2/3)<1e-14)
    tag = np.stack([a.ravel(),b.ravel()])
    W = float((tag**2).sum())
    K = np.linalg.norm(tag,axis=1).sum()
    check(abs(W-17/9)<1e-14 and abs(K-1-np.sqrt(8/9))<1e-14)
    state = tag.ravel()/np.sqrt(W)
    full = np.outer(state,state).reshape(2,16,2,16)
    cutoff = Q(61,88)
    print("v  postselection_probability  conditional_fidelity")
    for v in [Q(0),Q(1,2),cutoff,Q(3,4),Q(1)]:
        rho = full.copy()
        rho[0,:,1,:] *= float(v)
        rho[1,:,0,:] *= float(v)
        out = rho.sum(axis=(0,2))/2
        prob = np.trace(out)
        f = y.ravel()@out@y.ravel()/prob
        target = (v+(1-v)*Q(41,81))/(v+(1-v)*Q(17,9))
        check(abs(prob-float((v+(1-v)*Q(17,9))*Q(9,34)))<1e-14)
        check(abs(f-float(target))<1e-14 and (target>Q(2,3))==(v>cutoff))
        if v==cutoff:
            check(target==Q(2,3))
        if target>Q(2,3):
            gain=float(target-Q(2,3))
            check(gain*float(1-v)*K**2 <= 2*float(v)*(1-2/3-gain)+1e-14)
        print(str(v),f'{prob:.10f}',str(target))
    print("K",K,"W",W,"threshold",cutoff)

if __name__=="__main__":
    main()
