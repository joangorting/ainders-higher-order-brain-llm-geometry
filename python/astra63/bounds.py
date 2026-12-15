"""Aggregate integer certificate checks for the 152 archived empirical laws."""
from certify import X, I, need, certify, dyadic, tc, entropy, UNIT
from array63 import load
def witness(x):
    return int((sum(x)+x[0])%3==0)-int((sum(x)+x[1])%3==0)
w=list(map(witness,X))
def verify():
    bad=[0,0]
    widths=[]
    lower=[]
    defects=[]
    changes=[]
    ratios=[]
    for j,(obs,fit) in enumerate(load()[1]):
        p,q=dyadic(obs),dyadic(fit)
        (l,h),hp,eps,ok=certify(p,q)
        need(ok and l>0,'positive lower bound')
        a,b=tc(p,hp)
        if 10000*l>b: bad[j%2]+=1
        else: need(10000*h<a,'ambiguous threshold')
        widths.append(h-l)
        lower.append(l)
        defects.append(eps)
        d=min(x for x,v in zip(p,w) if v)
        for sign in [1,-1]:
            alt=[2*x+sign*d*v for x,v in zip(p,w)]
            need(min(alt)>0 and sum(alt)==2*sum(p),'law')
            change=hp[0]-entropy(alt)[1]
            changes.append(change)
            ratios.append(change//h)
            need(change*10000>30*UNIT and change>146*h,'lower bound')
    need(len(widths)==152 and bad==[16,24],'counts')
    print('Normalized dyadic inputs. Integer bounds on all 152 fifth-order entropy increments.')
    print('Maximum interval width, in 2^-112 nats:',max(widths))
    print('Maximum anchored contrast defect upper bound, same units:',max(defects))
    print('Maximum width < 2e-14 nats. Least I5 > 7.69e-7 nats.')
    need(max(widths)*10**14<2*UNIT and min(lower)*10**9>769*UNIT,'precision')
    print('I5/TC > 0.01%%: Cz %d/76, CAR %d/76. Remaining 112 strictly below.'%tuple(bad))
    print('304 synthetic entropy drops > 0.003 nats and > %d times original I5.'%min(ratios))
    print('Minimum entropy drop lower bound, in 2^-112 nats:',min(changes))
def controls():
    p=[1]*243
    q=[1]*243
    (l,h),_,_,ok=certify(p,q)
    need(l==0 and 0<=h<10**8 and ok,'independence')
    # An untrustworthy trial cannot produce a spurious narrow interval.
    x=[2+a for a in w]
    ref=certify(x,p)[0]
    need(ref[0]*100>UNIT,'nontrivial witness')
    (l,h),_,eps,_=certify(x,x)
    need(l==0 and h>=ref[1] and eps>UNIT//10,'log contrast defect')
    y=[1]*243
    y[I[0,0,0,0,0]]=1000
    (l,h),_,_,ok=certify(x,y)
    need(not ok and l==0 and h>=ref[1],'invalid primal')
    try: certify(x,[0]+p[1:])
    except ValueError: pass
    else: raise ValueError('zero support accepted')
    print('Independence, hidden interaction, misspecified trial, infeasible repair and support controls pass.')
if __name__=='__main__':
    controls()
    verify()
