"""Five-site sharpness of the three bounds, checked to within 1 part in 10^6.
Integer weights. Squared norm of log projection is bounded from above.
"""
from certificate import X,phi,UNIT,need,entropy,lognorm2,Q,dot

def check():
    w=phi[-1]
    m=10**8
    q=[m**x.count(1)*m**(2*(5-x.count(1))) for x in X]
    # q is a product law. Its support is all cells. The outer-cell mass tends to 1/32.
    delta=m**9
    f=[u+delta*z for u,z in zip(q,w)]
    y=[u-delta*z for u,z in zip(q,w)]
    need(min(f+y)>0 and sum(f)==sum(q)==sum(y) and sorted(f)==sorted(y),'laws')
    a,b=entropy(q)
    c,d=entropy(f)
    need(a>d,'entropy')
    l2=lognorm2(f)
    r2=Q(dot(w,w)*delta**2,sum(q)**2)
    # D(F||q) = H(q)-H(F) since log q has no top contrast.
    kl_ratio=16*r2/Q(b-c,UNIT)
    regret_ratio=64*Q(a-d,UNIT)/l2
    stability_ratio=256*4*r2/l2
    for name,value in [('KL',kl_ratio),('regret',regret_ratio),('stability',stability_ratio)]:
        need(Q(999999,1000000)<value<=1,name)
        print('%s sharpness ratio lower bound > 0.999999 (rounded %.10f).'%(name,value))

if __name__=='__main__':
    check()
