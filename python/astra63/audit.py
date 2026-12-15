"""Secondary, exploratory audit from aggregate laws. No individual outputs."""
import hashlib, json, os
from pathlib import Path
from itertools import product, permutations
import numpy as np

def require(test, why):
    if not test:
        raise ValueError(why)
base=Path(os.environ.get("A100_RESULTS","../track-b-a100-audit"))
for line in Path('Inputs.sha256').read_text().splitlines():
    digest,name=line.split()
    require(hashlib.sha256((base/name).read_bytes()).hexdigest()==digest,name)
main=json.loads((base/'main.json').read_text())
ladder=json.loads((base/'order_ladder.json').read_text())['refs']
head=json.loads((base/'oinfo_head2head.json').read_text())['refs']
eeg=json.loads((base/'eegmmidb_n100_exact.json').read_text())['bands']
data=np.load(base/'main.npz',allow_pickle=False)
P,Q=np.moveaxis(data['laws'],-2,0)
scores=data['scores']
states=data['states']
gap,pooled=data['gap'],data['pooled']
require(P.shape==Q.shape==(19,4,2,243) and scores.shape==(19,4,2,1000,7),'shapes')
require(np.array_equal(states,list(product(range(3),repeat=5))),'state order')
require(np.isfinite(scores).all() and (P>0).all() and (Q>0).all(),'invalid value')
for law in P,Q:
    require(abs(law.sum(-1)-1).max()<2e-15,'mass')
require(main['columns']==['Z','KL_nats','G','G_Q4','quartet_bound','TV','pooled_Z'],'column mapping')
def err(x,y):
    return float(np.max(np.abs(x-y)))
def fmt(x):
    return ' '.join('%.10g'%a for a in np.ravel(x))
def median(d):
    return np.median(d,axis=0)
print("152 archived laws (19 x 4 x 2), 999 surrogate scores per law")
def summary(x):
    return fmt(np.quantile(x,[0,.25,.5,.75,1]))
def entropy(x):
    return -(x*np.log(x)).sum(-1)
def kl(x,y):
    return (x*np.log(x/y)).sum(-1)
def parts(x):
    H=entropy(x)
    t=x.reshape(x.shape[:-1]+(3,)*5)
    singles=sum(entropy(x@np.eye(3)[s]) for s in states.T)
    fours=sum(entropy(t.sum(i).reshape(x.shape[:-1]+(81,))) for i in range(-5,0))
    return H,singles-H,3*H+singles-fours

# Simultaneous Newton minimization of log Z minus target moments. Orthogonal
# contrast coordinates are independent of the archived iterative fits.
B=np.array([[1.,1.,1.],[1.,0.,-1.],[1.,-2.,1.]])
B/=np.sqrt((B*B).mean(1,keepdims=True))
basis=np.array([np.prod(B[z,states],axis=1) for z in states]).T
orders=np.count_nonzero(states,axis=1)
require(err(basis.T@basis/243,np.eye(243))<1e-13,'basis')
def fit(k):
    X=basis[:,(orders>0)&(orders<=k)].copy()
    p=P.reshape(-1,243)
    m=p@X
    theta=np.zeros_like(m)
    for it in range(25):
        raw=theta@X.T
        w=np.exp(raw-raw.max(1,keepdims=True))
        q=w/w.sum(1,keepdims=True)
        M=q@X
        delta=m-M
        if abs(delta).max()<2e-15:
            print('Newton Q%d: %d parameters, %d updates, max moment error < 2e-15'%(k,X.shape[1],it))
            return q.reshape(P.shape)
        diff=(abs(delta).max(1)>1e-15)
        I=X.T@(q[diff,:,None]*X)-M[diff,:,None]*M[diff,None,:]
        step=np.linalg.solve(I,delta[diff,:,None])[...,0]
        size=np.maximum(1,abs(step@X.T).max(1,keepdims=True)/1.5)
        theta[diff]+=step/size
    raise ValueError('Newton did not converge')

laws={2:fit(2),3:fit(3),4:fit(4),5:P}
require(err(laws[4],Q)<1e-13,'archived Q4')
H,tc,om={},{},{}
for i,l in laws.items():
    H[i],tc[i],om[i]=parts(l)
I={2:tc[2],**{i:H[i-1]-H[i] for i in range(3,6)}}
for i in range(3,6):
    require(err(I[i],kl(laws[i],laws[i-1]))<2e-14,'decomposition')
require(err(tc[5],sum(I.values()))<2e-14,'total')
require(err(om[4]-om[5],3*kl(P,Q))<2e-14,'Omega')
print('Q4 archive error < 1e-13. KL ladder, TC sum and Omega identity errors < 2e-14.')
# Symmetric two-sided exact signed-rank p, with distinct nonzero magnitudes.
def wil(d):
    require(len(d)==19 and (abs(d)>1e-13).all() and (np.diff(sorted(abs(d)))>1e-13).all(),'ranks')
    tails=[1]
    obs=0
    for i,v in enumerate(d[np.argsort(abs(d))],1):
        tails=[x+y for x,y in zip(tails+[0]*i,[0]*i+tails)]
        if v>0: obs+=i
    return sum(c for j,c in enumerate(tails) if abs(j-95)>=abs(obs-95))/2**19
def compare(z,x):
    require(err(np.array(z),x)<3e-12,'cross-report disagreement')
def checkrow(rec,x):
    compare(rec['medians_Base_Mild_Mod_Rec'],median(x))
    compare(rec['mod_minus_base_median'],median(x[:,2]-x[:,0]))
    compare(rec['wilcoxon_mod_vs_base_p'],wil(x[:,2]-x[:,0]))
    compare(rec['wilcoxon_rec_vs_mod_p'],wil(x[:,3]-x[:,2]))
refs=('Ref0_Cz','Ref1_CAR')
for j,label in enumerate(refs):
    for k in range(2,6):
        rec=ladder[label]['I_order_'+str(k)]
        checkrow(rec,I[k][:,:,j])
        compare(rec['baseline_median_fraction_of_TC'],median(I[k][:,0,j]/tc[5][:,0,j]))
        checkrow(ladder[label]['Omega_Q'+str(k)],om[k][:,:,j])
    checkrow(head[label]['Omega(P) [total 5-ch O-info, nats]'],om[5][:,:,j])
print('All 16 order_ladder rows and 2 empirical Omega rows match levels, contrasts and signed-rank tests.')
s=scores[:,:,:,0]
cal=main['checks']['calibration']
for i,v in [(0,(P-Q)@gap/cal),(1,kl(P,Q)),(2,P@gap),(3,Q@gap),(5,abs(P-Q).sum(-1)/2),(6,(P-Q)@pooled/cal)]:
    require(err(s[...,i],v)<2e-10,'score '+str(i))
print('Six observed scores per law recomputed to < 2e-10 (archived calibration; quartet_bound excluded).')
def phase(name,a):
    diff=a[:,2]-a[:,0]
    loo=(diff-diff.mean(-1,keepdims=True))*1000/999
    stats=median(loo)
    p=(abs(stats)>=abs(stats[:,0:1])).mean(-1)
    ordered=np.sort(loo[:,:,0],axis=0)
    interv=ordered[[3,15] if name=='order only' else [4,14]].T
    if name=='Z': print('Z wider 4th/16th endpoints',fmt(ordered[[3,15]].T))
    print(name,'PT centered Mod-Base median Cz/CAR',fmt(stats[:,0]),'phase p',fmt(p))
    return stats[:,0],p,interv
for name,a,key in [('Z',scores[...,0],''),('order only',scores[...,0]-scores[...,6],'order_')]:
    M,p,ci=phase(name,a)
    compare(main[key+'phase_p'],p)
    compare(main[key+'interval'],ci)
    compare(main['median_order_specific_change' if key else 'median'],M)
for name,j in [('KL',1),('TV',5)]:
    phase(name,scores[...,j])
print('P[5th,15th] coverage under continuous iid median model',1-2*(1+19+171+969+3876)/2**19)
print('P[4th,16th] coverage under continuous iid median model',1-2*(1+19+171+969)/2**19)
for j,label in enumerate(refs):
    x=I[5][:,:,j]/tc[5][:,:,j]
    print(label,'I5/TC % quants',summary(100*x),'at/above 0.01%',(x>=1e-4).sum(),'/76')
    for a,b in [(0,2),(2,3)]:
        d=om[5][:,b,j]-om[5][:,a,j]
        e=om[2][:,b,j]-om[2][:,a,j]
        print(label,b,'minus',a,'paired Omega, Q2, residual median/mean/signed-rank p')
        for change in (d,e,d-e):
            print(fmt([median(change),change.mean(),wil(change)]))
        print('ratios medians/means',fmt([median(e)/median(d),e.mean()/d.mean()]),'positive residuals',(d>e).sum())
        if j==1 and a==0:
            print('paired residual sign CI',fmt(sorted(d-e)[4::10]),'abs residual/abs total',fmt(abs(d-e).sum()/abs(d).sum()))
print('CAR Mod-Base additive decomposition of mean (exploratory)')
contrasts=[]
for j in [1,0]:
    for a,b in [(0,2),(2,3)]:
        def col(x): return x[:,b,j]-x[:,a,j]
        columns=[col(om[5]),col(om[2]),col(om[5]-om[2])]+[col(om[k]-om[k-1]) for k in (3,4,5)]
        if j==1 and a==0:
            print('full, Q2, residual, Q3-Q2, Q4-Q3, Q5-Q4')
            print('means',fmt(np.mean(columns,axis=1)))
            print('signed ranks',fmt([wil(z) for z in columns]))
            print('all leave-one-out residual means',summary((sum(columns[2])-columns[2])/18))
        contrasts.extend(columns[:3])
d=om[5][:,2]-om[5][:,0]
print('CAR-Cz interaction, paired median/mean/p',fmt([median(d[:,1]-d[:,0]),(d[:,1]-d[:,0]).mean(),wil(d[:,1]-d[:,0])]))
d2=om[5][:,3]-om[5][:,2]
pvals=sorted(wil(x[:,j]) for x in (d,d2) for j in range(2))
print('four post-hoc Omega tests smallest p, Holm minimum',fmt([pvals[0],4*pvals[0]]))
def flips(D):
    # All sign patterns modulo global reversal. Also max-|score| across 12 changes.
    X=np.stack(D,axis=1)
    X=X/np.sqrt((X*X).sum(0))
    observed=abs(X.sum(0))
    individual=np.zeros(len(D),dtype=int)
    joint=individual.copy()
    for i in range(0,2**18,4096):
        bits=(np.arange(i,i+4096)[:,None]>>np.arange(19))&1
        stats=abs((1.-2.*bits)@X)
        individual+=(stats>=observed-1e-12).sum(0)
        joint+=(stats.max(axis=1,keepdims=True)>=observed-1e-12).sum(0)
    return individual/2**18,joint/2**18
p1,p12=flips(contrasts)
print('CAR/Cz, Mod-Base/Rec-Mod, observed/Q2/residual. Sign flip on mean, then 12-column max')
print(fmt(p1))
print(fmt(p12))
for label,v in eeg.items():
    print(label,'reported max_theorem5_err',fmt(v['max_theorem5_err']))

# Use an exactly cyclic projection of the stored binary64 template, and
# independently compare the orbit with the expected paired-column structure.
def orbit(x):
    t=x.reshape((3,)*5)
    return np.array([t.transpose(o).ravel() for o in permutations(range(5))])
g=gap.reshape((3,)*5)
cyc=np.mean([g.transpose(np.roll(np.arange(5),i)) for i in range(5)],0).ravel()
G=orbit(cyc)
require(err(cyc,gap)<5e-15 and err(G.mean(0),pooled)<1e-14,'symmetry')
contrast=basis[:,orders==5]/np.sqrt(243)
A=G@contrast
A0=A-A.mean(0)
r=(P-Q).reshape(-1,243)
u=r@contrast
require(err(r,u@contrast.T)<1e-13,'residual subspace')
def project(M,rank):
    _,sv,V=np.linalg.svd(M,full_matrices=False)
    require(sv[rank-1]>1e-4 and sv[rank]<1e-12,'numerical rank')
    print('rank',rank,'nonzero singular values',fmt(sv[:rank]))
    return ((u@V[:rank].T)**2).sum(1)/(u**2).sum(1)
print('Fraction of squared Euclidean fifth-order residual, five-number summaries')
allfrac=project(A,6)
orderfrac=project(A0,5)
fixed=(u@A[0])**2 / ((A[0]@A[0])*(u*u).sum(1))
print('single ordering',summary(fixed))
print('all orderings',summary(allfrac))
print('order only',summary(orderfrac))
print('invisible to orbit',summary(1-allfrac))
print('fraction of template squared norm in pooled component',fmt(np.sum(A.mean(0)**2)/np.mean(np.sum(A**2,1))))
print('six complementary pairs checked:',end=' ')
pairs=set()
for k,x in enumerate(A0):
    idx=np.where(np.max(abs(A0+x),axis=1)<1e-13)[0]
    require(len(idx)==10,'pairing')
    pos=np.where(np.max(abs(A0-x),axis=1)<1e-13)[0]
    require(len(pos)==10,'pairing')
    pairs.add(tuple(sorted((pos[0],idx[0]))))
require(len(pairs)==6,'pairs')
print(len(pairs))
