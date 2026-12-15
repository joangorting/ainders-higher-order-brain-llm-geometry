"""Recompute odd-subset capacities and both finite comparisons with integers.
Uses the triangular recurrence in Ainders Paper 2, section 6. Python 3.10+."""
from math import isqrt
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import bisect

def require(cond):
    if not cond:
        raise ArithmeticError("certificate failed")

def capacities():
    # Product over odd i of (1+x^i), times sum (-x)^(j(j+1)/2) = prod (1-x^(2i)).
    rhs = {j*(3*j-1): (-1 if j%2 else 1) for j in range(-800,801)}
    counts, widths, plus, minus = [], [], [], []
    total, j, tri = 0, 0, 0
    check = sha256()
    for n in range(1_400_001):
        if n == tri:
            if n:
                (plus if n%2 else minus).append(n)
            j += 1
            tri += j
        c = rhs.get(n,0) + sum(counts[n-i] for i in plus) - sum(counts[n-i] for i in minus)
        require(c>=0)
        counts.append(c)
        total += c
        if n<=325000:
            check.update(total.to_bytes(136,'big'))
        if n==325000:
            require(check.hexdigest()=='156bf0f24e949c852e8ab4de6a3cce63af3010aed9bc5823417a6e92a3879835')
            print("Paper 2 count digest matched through 325000",flush=True)
        for k in range(len(widths),total.bit_length()):
            require(total-c < (1<<k) <= total)
            widths.append(n)
        if len(widths)>2048:
            print("first capacity >= 2^2048",n, flush=True)
            return widths
    raise ArithmeticError('energy ceiling')

def verify(m,ell,ge):
    # For simplicity allow one extra state bit for the nonempty shell.
    q=m-(m-1).bit_length()
    shell=[]
    for p in range(m+1):
        shell.append(next((ge[i] for i in range(p,m+1) if ge[i]>=2 and
                          (1<<i)-1 >= (1<<p)*ge[i]*isqrt(ge[i])),None))
    total,cost,nshell=0,0,0
    receipt=['a\tb\tstrategy\tA\tB\tr\n']
    for a in range(m):
        for b in range(m,-1,-1):
            if a+b<=q or b==0:
                row=(1<<a)*((1<<b)-1)
                kind,A,B,r='direct',0,0,0
                break
            p,d=sorted((a,b))
            A,B=shell[p], max(ge[d],2)
            if A is None:
                continue
            r=q-1-(A-1).bit_length()
            if r>=0 and A+B<ge[r]: # D2(A+B) < 2^r
                require((1<<(bisect.bisect_right(ge,A)-1))-1 >= (1<<p)*A*isqrt(A))
                require(B>=ge[d])
                row=2*A*(1<<r)
                nshell+=1
                kind='shell'
                break
        require(row<=1<<q)
        total+=b
        cost+=row
        receipt.append(f'{a}\t{b}\t{kind}\t{A}\t{B}\t{r}\n')
    require(cost<=1<<m)
    lower=Fraction(total,(m+2)**2)
    u=max(m-2*ell-2,0)
    J=u*(u+1)//2
    D=10**12
    root=isqrt((D**2*((m+2)**2-J))//(m+2)**2)+1
    require(Fraction(root,D)**2>1-Fraction(J,(m+2)**2))
    upper=(Fraction(root,D)+Fraction(2,m))**2
    require(lower>upper)
    print(f'm={m} ell={ell} q={q} shell_rows={nshell} cells={total} J={J} cost/2^m={float(Fraction(cost,1<<m)):.9f}')
    print(f'lower={lower} ({float(lower):.10f}) upper={upper} ({float(upper):.10f})')
    Path(f'rows_{m}.tsv').write_text(''.join(receipt))

if __name__=="__main__":
    ge=capacities()
    verify(1024,128,ge)
    verify(2048,280,ge)
