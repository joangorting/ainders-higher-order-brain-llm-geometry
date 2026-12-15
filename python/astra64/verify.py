"""Orientation audit of raw and exactly repaired Cambridge tables."""
from fractions import Fraction as Q
from array63 import load
from certificate import X, I, B, UNIT, need, dyadic, dot, phi, norm, project, H, bracket

def main():
    gap,tables=load()
    scale=max(w.as_integer_ratio()[1] for w in gap)
    g=dyadic(gap)
    need(all(Q(u,scale)==Q(w) for u,w in zip(g,gap)),'kernel scale')
    for j,u in enumerate(phi):
        need(norm[j]==6**(5-sum(B[j]))*2**sum(B[j]),'norm')
        need(all(dot(u,v)==0 for v in phi[:j]),'basis')
    orient=[[g[I[tuple(2-a if b else a for a,b in zip(x,s))]] for x in X] for s in B]
    coeff=[dot(u,g) for u in phi]
    need(all(coeff),'singular kernel')
    w=[Q(c*c,d*scale**2) for d,c in zip(norm,coeff)]
    need(sum(w)==Q(dot(project(g),project(g)),(H*scale)**2),'projection')
    ratio=max(w)/min(w)
    need(82**2<ratio<83**2,'condition')
    need(22*sum(w)<10**5*w[0]<23*sum(w),'invariant fraction')
    print('Cambridge g: rank 32/32, Euclidean condition number in (82,83).')
    print('Sign-invariant fraction of squared fifth-order kernel norm in (0.022%,0.023%).')
    print('Fraction rounded: %.9f%%'%(100*w[0]/sum(w)))
    print('Kernel R_g from exact projection: %.12f'%Q(max(project(g))-min(project(g)),H*scale))
    signs=[[(-1)**dot(b,s) for s in B] for b in B]
    anchors=[I[tuple(2*a for a in b)] for b in B]
    widths=[]
    radii=[]
    mins=[]
    peaks=[]
    global_change=0
    raw_change=0
    mixed=0
    for obs,fit in tables:
        p,q=dyadic(obs),dyadic(fit)
        raw=[a*sum(q)-b*sum(p) for a,b in zip(p,q)]
        literal=[dot(raw,u) for u in orient]
        need(min(literal)<0<max(literal),'literal signs')
        raw_change+=int(literal[0]*literal[-1]<0)
        l,h,r2,f,v=bracket(p,q)
        need(l>0,'nonpositive I5')
        widths.append(h-l)
        radii.append(r2)
        scores=[dot(v,u) for u in orient]
        a=[v[i] for i in anchors]
        out=[]
        for W,c in zip(signs,coeff):
            value=dot(W,scores)
            need(value==dot(W,a)*c,'diagonal')
            out.append(value//c)
        need(all(dot(out,row)==32*u for u,row in zip(v,zip(*phi))),'recovery')
        need(sum(y*y*n for y,n in zip(out,norm))==1024*dot(v,v),'energy')
        need(sum(scores)==-v[I[(1,)*5]]*coeff[0],'average')
        # For true optimizer y with H(y)>=H(f), |dot(y-f,g)|^2 <= r2*||Pi g||^2.
        need(all(Q(sc,scale*sum(f))**2>r2*sum(w) for sc in scores),'uncertified sign')
        mins.append(Q(min(map(abs,scores)),scale*sum(f)))
        peaks.append(Q(min(-min(scores),max(scores)),scale*sum(f)))
        need(all(sc*u>0 for sc,u in zip(scores,literal)),'change under repair')
        global_change+=int(scores[0]*scores[-1]<0)
        mixed+=int(min(scores)<0<max(scores))
    need(max(widths)*10**25<4*UNIT and max(radii)*10**26<8 and min(mins)*10**8>4,"certificate precision")
    need(len(tables)==mixed==152 and global_change==raw_change==133,'totals')
    print('152/152 repaired tables, 4864/4864 exact sign checks against certified fit uncertainty.')
    print('152/152 attain both signs. All five axes reversed: 133/152 change sign.')
    print('Literal normalized dyadics, exact feasible repairs and true Q4 agree on every sign.')
    print('152/152 Walsh diagonalizations, inverse reconstructions, means and energies exact.')
    print('Maximum I5 width in units of 2^-112 nats:',max(widths))
    print('Maximum squared stability radius %.5g; minimum score magnitude %.5g; minimum two-sided peak %.5g.'%
          (max(radii),min(mins),min(peaks)))
    print('Maximum width %.5g nats.'%Q(max(widths),UNIT))

if __name__=='__main__':
    main()
