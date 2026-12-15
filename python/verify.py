"""Finite exact cross-checks, independent of Lean. Floating point only at the two API boundaries."""
import itertools as it
import re
from fractions import Fraction as F
from pathlib import Path
from deps.gromov import gromov_delta_norm_5
from pentagram_synergy_kernel import pentagram_synergy

def need(ok,why):
    if not ok:
        raise ValueError(why)

V=range(5)
edges=list(it.combinations(V,2))
letters="abcdefghij"
def ei(i,j):
    return edges.index(tuple(sorted((i,j))))
def representation(p):
    return tuple(sorted(ei(p[j-1],p[j]) for j in V))
def sign(p):
    return sum(i>j for i,j in it.combinations(p,2))%2

classes=[set(),set()]
for perm in it.permutations(V):
    classes[sign(perm)].add(representation(perm))
need(len(classes[0])==len(classes[1])==6 and not classes[0]&classes[1],'tour enumeration')
quads=[]
for a,b,c,d in it.combinations(V,4):
    quads.append([(ei(a,b),ei(c,d)),(ei(a,c),ei(b,d)),(ei(a,d),ei(b,c))])
triangles=[(ei(i,j),ei(i,k),ei(j,k)) for i,j,k in it.combinations(V,3)]
owners=['0','1','2','3','02','03','12','13','14','24']
def cutrow(pair):
    i,j=map(str,pair)
    return [k for k,c in enumerate(owners) if (i in c)!=(j in c)]
rows=list(map(cutrow,edges))
def static():
    here=Path(__file__).resolve().parent
    g=(here.parent/'lean/astra62/Goal62.lean').read_text()
    ts=[tuple(map(int,re.findall('[0-4]',s))) for s in re.findall(r'!\[(.*?)\]',(here/'deps/tours.txt').read_text())]
    need(len(ts)==12,'tour file')
    for k,name in enumerate(('E','O')):
        r=g.split('def '+name+' (x : Net) :=')[1].split('def ')[0]
        vals=[tuple(letters.index(i) for i in re.findall('x[.]([a-j])',s))
              for s in re.findall(r'\((x\.[a-j](?:\+x\.[a-j]){4})\)',r)]
        need(vals==[representation(p) for p in ts[6*k:6*k+6]] and set(vals)==classes[k],name)
    vals=[sorted('uvwzlkrsyb'.index(i) for i in re.findall('a[.]([a-z])',s))
          for s in g.split('def cut (a : Weights) : Net :=')[1].split('⟩')[0].split(',')]
    need(vals==rows,'cut transcription')
    mm=[tuple(sorted(letters.index(i) for i in s)) for s in re.findall(
        r'tri x[.]([a-j]) x[.]([a-j]) x[.]([a-j])',g)]
    need(sorted(mm)==triangles,'triples')
    triples=[]
    for line in g.split('def Q (x : Net) :=')[1].split('def E')[0].splitlines():
        if 'topGap' not in line: continue
        vals=[letters.index(i) for i in re.findall('x[.]([a-j])',line)]
        triples.append(sorted(tuple(sorted(vals[j:j+2])) for j in (0,2,4)))
    need(sorted(triples)==sorted(sorted(q) for q in quads),'quartets')
    print('Lean input cross-check: 10 triangles, 5 quartets, 10 cuts, 12 Paper 4 tours, 120 permutations')
def ceiling(t):
    return min(t/(1+3*t),(2-t)/(8-t),(4-3*t)/(16-8*t))
def metrics(x,api=False):
    e,o=(max(sum(x[i] for i in y) for y in group) for group in classes)
    m=abs(e-o)
    p=max(e,o)
    d=max(x)
    q=0
    for quad in quads:
        _,b,c=sorted(x[i]+x[j] for i,j in quad)
        q=max(q,c-b)
    need(0<=q<=d and m<=2*q and 2*d+3*m<=p and 4*m+2*q<=p and
         3*m+2*q<=4*d and 2*m+3*q<=4*d,'facet')
    t,s=F(q,d),F(m,p)
    need(0<=s<=ceiling(t),'range')
    if api:
        v=[[0 if i==j else float(x[ei(i,j)]) for j in V] for i in V]
        pe,po,_,ps=pentagram_synergy(v)
        need(abs(pe-float(e))<1e-12 and abs(po-float(o))<1e-12 and
             abs(ps-float(s))<1e-12 and abs(gromov_delta_norm_5(v)-float(t/2))<1e-12,'API drift')
    return t,s
def exhaustive():
    n=high=0
    for x in it.product(range(1,4),repeat=10):
        if any(2*max(x[i],x[j],x[k])>x[i]+x[j]+x[k] for i,j,k in triangles):
            continue
        t,s=metrics(x,True)
        n+=1
        high+=s==F(1,5)
    need(high==12,'unit 5-cycle extremizers')
    print('Integer metrics on {1,2,3}: %d metrics among %d arrays, %d at score 1/5; both numerical APIs agree' % (n,3**10,high))
def mix(a,b,u):
    return [x*(1-u)+y*u for x,y in zip(a,b)]
def distances(w):
    return [sum(w[k] for k in row) for row in rows]
def samples():
    hi=[[1]+[0]*9,[F(x,4) for x in (0,0,0,0,1,1,0,1,1,1)],
        [F(x,5) for x in (0,0,0,0,1,2,0,1,1,1)],
        [F(x,4) for x in (0,0,0,0,1,2,0,1,0,0)]]
    lo=[[F(1,2)]*4+[0]*6,[0]*4+[F(1,4)]*4+[0]*2]
    n=0
    for k in range(101):
        t=F(k,100)
        if t<=F(1,2): z=mix(hi[0],hi[1],2*t)
        elif t<=F(4,5): z=mix(hi[1],hi[2],(10*t-5)/3)
        else:z=mix(hi[2],hi[3],5*t-4)
        l=mix(lo[0],lo[1],t)
        for j in range(21):
            y=ceiling(t)*F(j,20)
            p0,p1=(sum(distances(w)[i] for i in (0,3,4,7,9)) for w in (l,z))
            a=y*p0/((ceiling(t)-y)*p1+y*p0) if t else F(0)
            w=mix(l,z,a)
            x=distances(w)
            need(min(w)>=0 and min(x)>0 and max(x)==1,'certificate')
            need(metrics(x,True)==(t,y),'attainment')
            n+=1
    print('Rational (t,s) targets realized exactly: %d including both knots and t=1' % n)
if __name__=='__main__':
    static()
    exhaustive()
    samples()
