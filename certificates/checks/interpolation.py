"""12n_846 | Arithmetic check for the five-fold cover, 2026-12-14.
Run with Python 3.9 or later. Standard library, no input, no network, no writes.
The mathematical implication and its limits are in the accompanying note.
Source: https://knotinfo.org/homelinks/database_download.php
KnotInfo row 12n_846, fields pd_notation and alexander_polynomial.
"""
from math import isqrt
from itertools import permutations

Q, P, N = 701, 2803, 5
# KnotInfo 12n_846, pd_notation, 2026-12-13 public download
PD = [[1,7,2,6],[12,4,13,3],[14,5,15,6],[7,16,8,17],[22,10,23,9],
      [20,12,21,11],[18,13,19,14],[15,24,16,1],[2,17,3,18],[4,20,5,19],
      [10,22,11,21],[8,24,9,23]]
def check(b, message):
    if not b:
        raise ArithmeticError(message)
def relations():
    # Every triple means W X = Y W. A global mirror does not affect the order.
    ends = sorted(a for a,b,c,d in PD)
    def arc(i):
        return sum(e < i for e in ends) % len(ends)
    check(sorted(e for row in PD for e in row)==sorted(list(range(1,25))*2),'PD entries')
    for a,b,c,d in PD:
        check((c-a)%24==1 and (d-b)%24 in (1,23) and arc(b)==arc(d),'PD order')
        x,y = (arc(a),arc(c)) if (d-b)%24==1 else (arc(c),arc(a))
        yield arc(b), x, y

rel = list(relations())
n = len(rel)
def delta(x):
    return 5*(x-1)**4 + x*x
def colors(lam):
    # The final generator is normalized to 0. Solve all crossings by row reduction.
    rows = []
    for w,x,y in rel:
        row = [0]*n
        row[w] += 1-lam
        row[x] += lam
        row[y] -= 1
        rows.append([z%Q for z in row])
    rows.append([0]*(n-1)+[1])
    pivots = []
    for j in range(n):
        h = len(pivots)
        b = next((i for i in range(h,len(rows)) if rows[i][j]),None)
        if b is None:
            continue
        rows[b],rows[h] = rows[h],rows[b]
        inv = pow(rows[h][j],-1,Q)
        rows[h] = [(z*inv)%Q for z in rows[h]]
        for i in range(len(rows)):
            if i!=h:
                rows[i] = [(a-rows[i][j]*b)%Q for a,b in zip(rows[i],rows[h])]
        pivots.append(j)
    free = sorted(set(range(n))-set(pivots))
    check(len(free)==1, 'wrong eigenspace dimension')
    u = [0]*n
    u[free[0]] = 1
    for i,j in enumerate(pivots):
        u[j] = -rows[i][free[0]] % Q
    check(u[-1]==0 and all((u[w]+lam*(u[x]-u[w])-u[y])%Q==0 for w,x,y in rel),
          'invalid coloring')
    return u

# P = 3 mod 4. A pair (a,b) denotes a + b i with i^2 = -1.
zero,one = (0,0),(1,0)
def add(x,y):
    return ((x[0]+y[0])%P, (x[1]+y[1])%P)
def sub(x,y):
    return ((x[0]-y[0])%P, (x[1]-y[1])%P)
def mul(x,y):
    a,b=x
    c,d=y
    return ((a*c-b*d)%P, (a*d+b*c)%P)
def inv(x):
    a,b=x
    s=pow(a*a+b*b,-1,P)
    return (a*s%P,-b*s%P)
def power(x,k):
    y=one
    while k:
        if k%2: y=mul(x,y)
        x=mul(x,x)
        k//=2
    return y

zeta = (488,726)
Z = [power(zeta,d) for d in range(Q)]
e,f = 210,464
u,v = colors(e),colors(f)
U = [[u[i]*pow(e,j,Q)%Q for j in range(N)] for i in range(n)]
V = [[v[i]*pow(f,j,Q)%Q for j in range(N)] for i in range(n)]
def det(rows):
    # Sparse Gaussian elimination over F_(P^2).
    ans=one
    for j in range(len(rows)):
        h=next((i for i in range(j,len(rows)) if rows[i].get(j,zero)!=zero),None)
        if h is None: return zero
        if h!=j:
            rows[j],rows[h]=rows[h],rows[j]
            ans=sub(zero,ans)
        diag=rows[j][j]
        ans=mul(ans,diag)
        div=inv(diag)
        tail=[(k,z) for k,z in rows[j].items() if k>j and z!=zero]
        for row in rows[j+1:]:
            x=row.get(j,zero)
            if x==zero: continue
            factor=mul(x,div)
            for k,z in tail:
                row[k]=sub(row.get(k,zero),mul(factor,z))
    return ans

def fox(a,b,t):
    # Dropping the final relation and generator leaves 11 x 11 blocks.
    # For the relator W X W^-1 Y^-1 the Fox blocks
    # at (W,X,Y) are (I-Y, W, -I), evaluated at the representation.
    rows=[]
    for w,x,y in rel[:-1]:
        for j in range(N):
            row={}
            def put(i,k,z):
                if i!=n-1:
                    key=N*i+k
                    row[key]=add(row.get(key,zero),z)
            def phase(i):
                return Z[(a*U[i][j]+b*V[i][j])%Q]
            l=(j+1)%N
            g=t if l==0 else one
            put(w,j,one)
            put(w,l,sub(zero,mul(phase(y),g)))
            put(x,l,mul(phase(w),g))
            put(y,j,sub(zero,one))
            rows.append(row)
    return det(rows)

def interpolate(a,b):
    # Only j=4 rows contain t, hence degree <=11. Newton interpolation
    # with 12 distinct evaluation points gives the entire determinant.
    h=[zero]
    basis=[one]
    for m in range(n):
        x=(m,0)
        d=mul(sub(fox(a,b,x),value(h,x)),inv(value(basis,x)))
        h=polyadd(h,[mul(c,d) for c in basis])
        basis=polyadd([zero]+basis,[mul(c,(-m,0)) for c in basis])
    for x in [(3,2),(17,5)]:
        check(value(h,x)==fox(a,b,x),'interpolation failed')
    return h
def polyadd(h,k):
    length = max(len(h),len(k))
    return [add(a,b) for a,b in zip(h+[zero]*(length-len(h)),k+[zero]*(length-len(k)))]
def value(h,x):
    y=zero
    for c in reversed(h): y=add(c,mul(x,y))
    return y
def derivative(h,t):
    return value([mul(c,(j,0)) for j,c in enumerate(h)][1:],t)

def integral_presentation():
    # Abelianize the Reidemeister-Schreier presentation after killing m^5.
    # Each generator s[j,i] is m^j g_i m^(-j-1) with indices
    # taken cyclically modulo five in the branched cover.
    matrix = []
    for w,x,y in rel[:-1]:
        for j in range(N):
            row = [0]*(N*(n-1))
            for i,k,c in [(w,j,1),(x,j+1,1),(w,j+1,-1),(y,j,-1)]:
                if i != n-1:
                    row[i*N + k%N] += c
            matrix.append(row)
    return matrix

def bareiss(M):
    # Fraction-free elimination, including row swaps.
    m,sign,prev = len(M),1,1
    for k in range(m-1):
        h = next((i for i in range(k,m) if M[i][k]), None)
        if h is None:
            return 0
        if k != h:
            M[k], M[h] = M[h], M[k]
            sign = -sign
        pivot = M[k][k]
        for i in range(k+1,m):
            for j in range(k+1,m):
                z = M[i][j]*pivot - M[i][k]*M[k][j]
                M[i][j], rem = divmod(z,prev)
                check(rem==0,'Bareiss division')
            M[i][k] = 0
        prev = pivot
    return sign*M[-1][-1]

def resultant(t):
    # det Delta(S), for S^5=t I. A cross-check using KnotInfo's ordinary
    # Alexander polynomial 5 - 20X + 31X^2 - 20X^3 + 5X^4.
    coeff = [5,-20,31,-20,5]
    total = 0
    for perm in permutations(range(N)):
        term = 1
        for i,j in enumerate(perm):
            term *= coeff[(j-i)%N] * (t if j<i else 1)
            if sum(k>j for k in perm[:i])%2:
                term = -term
        total += term
    return total

def run():
    for p in (Q,P,N):
        check(p>1 and all(p%d for d in range(2,isqrt(p)+1)), 'not prime')
    check(P%4==3 and P%Q==Q-1, 'wrong residue characteristic')
    check(zeta!=one and power(zeta,Q)==one and power(zeta,P)==inv(zeta),
          'failure of conjugation or root order')
    check([s for s in range(1,Q) if pow(s,N,Q)==1 and delta(s)%Q==0]==[e,f]
          and e*f%Q==1, 'eigenvalues')
    order = abs(bareiss(integral_presentation()))
    check(order==resultant(1)==Q**2, 'H1 order')
    print('Branched H1 order', order, 'eigenvalues', e, f)
    print('u',u)
    print('v',v)

    t0,t1 = (1947,2530),(97,1339)
    for t in (t0,t1):
        check(t not in (zero,one) and power(t,P)==inv(t), 'not fixed by involution')
    h0 = interpolate(0,0)
    h1 = interpolate(1,3)
    for m in range(n):
        check(value(h0,(m,0))==((-m**3*resultant(m))%P,0),
              'ordinary Alexander test')
    for a,b,h,t,w in [(0,0,h0,t0,(1581,1493)),(1,3,h1,t1,(53,2653))]:
        check(fox(a,b,t)==value(h,t)==zero, 'expected root')
        check(derivative(h,t)==w and w!=zero, 'not a simple root')
        print('character', (a,b), 'root', t, 'derivative', w)
    check(fox(0,0,t1)==value(h0,t1)==(113,1984), 'trivial at mixed root')
    print('D_00 at mixed root', value(h0,t1))

    # Report also the misses from the initial three choices of mixture.
    # The parametrization omits -1, which is added separately. t=1 is excluded.
    unit = {mul((1,i),inv((1,-i))) for i in range(1,P)} | {(P-1,0)}
    check(len(unit)==P and one not in unit, 'unit circle')
    counts = []
    for h in [interpolate(1,1),interpolate(1,2),h1]:
        counts.append(sum(value(h,t)==zero and derivative(h,t)!=zero for t in unit))
    check(counts==[0,0,2], 'unexpected exploratory counts')
    print('Simple roots away from 1 for (1,b), b=1,2,3', counts)

    for d in range(1,Q):
        check(fox(d,0,t0)!=zero and fox(0,d,t0)!=zero, ('axis collision',d))
        b = -3*pow(d,-1,Q)%Q
        check((d*b+3)%Q==0 and fox(d,b,t1)!=zero, ('pair collision',d))
    print('Axis nonzeros 1400/1400, paired nonzeros 700/700')
    # An intentionally wrong sign yields a collision already at d=1.
    plus_sign_partner = (1, 3*pow(1,-1,Q)%Q)
    check(fox(*plus_sign_partner,t1)==zero, 'wrong-sign control')
    # A squared factor must not be accepted as a simple root.
    square=[zero]*(2*len(h1)-1)
    for j,x in enumerate(h1):
        for k,y in enumerate(h1):
            square[j+k]=add(square[j+k],mul(x,y))
    check(value(square,t1)==derivative(square,t1)==zero, 'double-root control')
    print('Controls passed. This verifies the finite arithmetic only.')

if __name__=='__main__':
    run()
