"""Integer law checks, decision tests and summary arithmetic independent of the simulator."""
from itertools import product
from fractions import Fraction as Q
import json
from heldout import logs,pool,reject_at_inverse
from certify import need,X,I,UNIT,surprise
from collections import Counter

def law():
    # 16 signed sums, fixing the last sign. Values are scaled by 162.
    n=0
    for s in product((-1,1),repeat=4):
        h=[sum((b-1)*z for b,z in zip(x,s+(1,)))%3 for x in X]
        a=[2*int(z==0) for z in h]
        b=[int(z!=0) for z in h]
        need(all(c+2*d==2 for c,d in zip(a,b)),'mixture')
        for p in (a,b):
            need(sum(p)==162,'law')
            for j in range(5):
                cnt=Counter()
                for x,w in zip(X,p): cnt[x[:j]+x[j+1:]]+=w
                need(set(cnt.values())=={2} and len(cnt)==81,'proper')
            # Convert independently jittered middle bins to sign with an independent fair coin.
            cnt=Counter()
            for x,w in zip(X,p):
                choices=[(0,1) if z==1 else (z//2,) for z in x]
                for y in product(*choices): cnt[y]+=w*(2**(5-x.count(1)))
            need(set(cnt.values())=={162} and len(cnt)==32,'binary')
            n+=1
    print(n,'emission laws, all proper marginal and median sign checks passed')
    # Exact direct pair sum, last orientation. Simultaneous permutations preserve K.
    def k(x,y):
        return (-1)**(5-sum(i==j for i,j in zip(x,y)))*2**sum(i==j for i,j in zip(x,y))
    z=sum((a[i]*a[j]+2*b[i]*b[j])*k(x,y) for i,x in enumerate(X) for j,y in enumerate(X))
    need(z==3*162*162,'lag')
    T=15872
    # E of the top Pearson energy in true tertiles. Exact geometric sum.
    rho=Q(37,38)
    e=32+2*rho/(1-rho)-2*rho*(1-rho**T)/(T*(1-rho)**2)
    need(Q('105.8228')<e<Q('105.8230'),'power')
    print('retained lag',Q(z,3*162**2),'power %.9f iid 32'%(float(e)))

def decision():
    u=[1]*243
    family=[[3+int(sum(x)%3==j) for x in X] for j in range(3)]
    r=family[0]
    need(pool(family)==[10]*243,'uniform null')
    # One independent source, replicated observations may not be counted independently.
    def test(bags): return reject_at_inverse(bags,r,u)
    need(not any(test([p]) for p in family),'one source')
    need([test([p]*810) for p in family]==[True,False,False],'clones')
    need(not test(family*270),'balanced null')
    need(not reject_at_inverse([r]*810,r,None),'trivial F')
    a,b,c=logs([r]*810,r,u)
    need(a<=b<=c and c-a<10**10,'positive')
    print('810 independent deterministic alternative bags, log E %.10f'%(a/UNIT))
    print('null uniform latent offset, 1 source rejects 0/3, 810 false copies reject 1/3')
    # Independent documents need not be the same length.
    need(logs([r,[7*x for x in r]],r,u)==logs([r,r],r,u),'equal weights')
    for args in (([r],r,[2]+u[1:]),([r],[0]+r[1:],u),([r],r,[0]*243),([],r,u)):
        try: logs(*args)
        except ValueError: continue
        raise RuntimeError('invalid test accepted')
    print('four invalid inputs rejected')

def report():
    q=json.load(open('qwen25_and_sensitivity_exact_ipf.json'),parse_float=Q)['qwen25_05b']
    rec=q['PRETRAINED_Qwen25_RealText']['MidTop5PCs_K3']
    k=rec['KL5']
    need(rec['T']==15872 and rec['B']==499 and rec['K']==3,'match')
    print('reported real-text ternary I5 %.12f, 2T I5 %.9f'%(k,2*rec['T']*k))
    for t,b in [(20,904),(500,1874)]:
        l,h=surprise(1,t)
        need((b-1)*k*UNIT<l<=h<b*k*UNIT,'ceil')
        print('if held-out pooled I5 equals that value, threshold',t,'requires at least',b,'bags')
if __name__=='__main__':
    law()
    decision()
    report()
