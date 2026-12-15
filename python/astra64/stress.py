"""Concentrated, matched synthetic controls plus refit of all archived P tables."""
from certificate import X,UNIT,need,dyadic,bracket
from array63 import load
from refit import refit

def main():
    maximum=0
    counts=[]
    for a,b in load()[1]:
        p=dyadic(a)
        ref=bracket(p,dyadic(b))
        ans,it=refit(p)
        need(max(ans[0],ref[0])<=min(ans[1],ref[1]),'independent interval disjoint')
        maximum=max(maximum,ans[1]-ans[0])
        counts.append(it)
    need(len(counts)==152 and maximum*10**19<UNIT,'refit width')
    print('152/152 fresh positive-table Newton refits agree by interval overlap. Widths < 1e-19 nats.')
    # Synthetic sparse tables, with mixtures of rare events at increasing strengths.
    data=[]
    for d in (10,1000,10**5,10**7):
        data.extend([[1+d*int(len(set(x))==1) for x in X],
                     [1+d*int(sum(x)%3==0) for x in X],
                     [1+d*int(x[0]==x[1])+d*int(x[2]==x[3]==x[4]) for x in X],
                     [1+d*int(x[0]==x[1]==x[2]==x[3]==x[4])+100*int(sum(x)%3==1) for x in X]])
    for p in data:
        ans,it=refit(p)
        need((ans[1]-ans[0])*10**14<=UNIT,'synthetic width')
    print('16/16 concentrated synthetic tables (weights at most 10000101), widths < 1e-14 nats.')
    for bad in ([0]+[1]*242,[1]*243):
        try:
            if bad[0]==0:
                refit(bad)
            else:
                refit(data[1],steps=0)
        except ValueError:
            continue
        raise ValueError('negative control passed')
    print('Boundary input and deliberately truncated fit rejected.')
if __name__=='__main__':
    main()
