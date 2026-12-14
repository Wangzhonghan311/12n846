"""Exact certificate for 12n_846.  Python >=3.9. No input, dependencies or network.
Read the accompanying preprint for the mathematical interpretation. Run python3 verify.py.
The finite test uses ranks over the PRIME field, with no polynomial interpolation.
"""
from math import isqrt

q, r = 701, 2803
# KnotInfo, 12n_846, pd_notation (order of rows matters only for the minor).
PD = [(1,7,2,6),(12,4,13,3),(14,5,15,6),(7,16,8,17),
      (22,10,23,9),(20,12,21,11),(18,13,19,14),(15,24,16,1),
      (2,17,3,18),(4,20,5,19),(10,22,11,21),(8,24,9,23)]
DT = 'lalcFGhKJIlABED.010111011000'  # SnapPy HT_links, K12n846
U = (700,115,673,565,538,539,540,649,680,5,1,0)
V = (700,525,25,134,160,161,162,54,167,140,1,0)
E, F = 210, 464
root, t0, t1 = (488,726), (1947,2530), (97,1339)
one = (1,0)

def require(ok, why):
    if not ok:
        raise ArithmeticError(why)

def crossings():
    # The arc of a strand label ends at the next incoming underpass.
    # Number arcs 0..11 by their ending labels, in increasing order.
    require(sorted(x for row in PD for x in row) == sorted(list(range(1,25))*2),
            'strand counts')
    ends = sorted(row[0] for row in PD)
    require(len(set(ends))==12, 'underpasses')
    def arc(k):
        return next((j for j,c in enumerate(ends) if k<=c),0)
    def step(k):
        return k%24 + 1
    code, triples = {}, []
    for a,b,c,d in PD:
        require(c==step(a) and (step(b)==d or step(d)==b) and arc(b)==arc(d),
                'PD convention')
        x,y = (a,c) if step(b)==d else (c,a)
        triples.append((arc(b),arc(x),arc(y)))
        # Turn the entire diagram over, swapping over/under and reversing
        # the planar cyclic order together. Encode with Spherogram flips.
        u,v,w,z = (b,a,d,c) if step(b)==d else (d,c,b,a)
        o = v if step(v)==z else z
        require(step(u)==w and (u+o)%2==1, 'DT parities')
        bit = int((u<o) == (o==z))
        code[u if u%2 else o] = (-o if u%2 else u,bit)
    require(sorted(code)==list(range(1,25,2)), 'DT odd labels')
    pairs = [code[k] for k in sorted(code)]
    letters = ''.join(chr((97 if x>0 else 65)+abs(x)//2-1) for x,_ in pairs)
    require('lal'+letters+'.'+''.join(str(b) for _,b in pairs)==DT,'census identity')
    return triples

def presentation(triples):
    # 5 blocks of 11 rows. The last arc is m and s[j,m] is identically 1.
    rows=[]
    for j in range(5):
        for w,x,y in triples[:-1]:
            row=[0]*55
            for level,arc,c in [(j,w,1),(j,y,-1),(j+1,x,1),(j+1,w,-1)]:
                if arc!=11:
                    row[11*(level%5)+arc]+=c
            rows.append(row)
    return rows

def integral_det(rows):
    # Integer Euclidean row operations. No rational or floating arithmetic.
    det=1
    for i in range(len(rows)):
        for j in range(i+1,len(rows)):
            while rows[j][i]:
                k=rows[i][i]//rows[j][i]
                rows[i],rows[j]=rows[j],[a-k*b for a,b in zip(rows[i],rows[j])]
                det=-det
        det*=rows[i][i]
    return det

def mul(a,b):
    return ((a[0]*b[0]-a[1]*b[1])%r,(a[1]*b[0]+a[0]*b[1])%r)

def powers(z,n):
    ans=[one]
    for _ in range(n):
        ans.append(mul(ans[-1],z))
    return ans

def corank(rows):
    # Row echelon form over F_r. A row is a sparse dictionary.
    pivots={}
    for row in rows:
        while row:
            j=min(row)
            a=row[j]
            if j not in pivots:
                h=pow(a,-1,r)
                pivots[j]={k:h*b%r for k,b in row.items()}
                break
            for k,b in pivots[j].items():
                v=(row.get(k,0)-a*b)%r
                if v:
                    row[k]=v
                else:
                    row.pop(k,None)
    return len(rows)-len(pivots)

def nullity(triples,Z,a,b,t,jet=False):
    # A pair x+iy acts on F_r^2 by the 2x2 block [[x,-y],[y,x]].
    # If jet, use [[P(t),0],[P'(t),P(t)]] before restriction of scalars.
    rows=[{} for _ in range(220 if jet else 110)]
    def put(i,j,z,sign):
        x,y=z
        for l,k,c in ((i,j,x),(i,j+1,-y),(i+1,j,y),(i+1,j+1,x)):
            v=(rows[l].get(k,0)+sign*c)%r
            if v:
                rows[l][k]=v
            else:
                rows[l].pop(k,None)
    for level in range(5):
        A=a*pow(E,level,q)%q
        B=b*pow(F,level,q)%q
        phase=[Z[(A*u+B*v)%q] for u,v in zip(U,V)]
        for h,(w,x,y) in enumerate(triples[:-1]):
            i=2*(11*level+h)
            for arc,up,z,sign in [(w,0,one,1),(y,0,one,-1),
                                  (x,1,phase[w],1),(w,1,phase[y],-1)]:
                if arc==11:
                    continue
                j=2*(11*((level+up)%5)+arc)
                wrap=level+up==5
                value=mul(t,z) if wrap else z
                put(i,j,value,sign)
                if jet:
                    put(i+110,j+110,value,sign)
                    if wrap:
                        put(i+110,j,z,sign)
    return corank(rows)

def main():
    require(all(p>1 and all(p%d for d in range(2,isqrt(p)+1)) for p in (q,r,5)),
            'primality')
    require(r%q==q-1 and r%4==3,'field')
    R=crossings()
    require(R==[(3,1,0),(2,7,6),(3,7,8),(9,3,4),
                (5,0,11),(6,11,10),(7,9,10),(0,8,9),
                (9,1,2),(10,3,2),(11,6,5),(0,5,4)],'printed crossing triples')
    determinant=integral_det(presentation(R))
    require(determinant==-q*q,'branched cover')
    order=abs(determinant)
    require(E!=F and E*F%q==1,'eigenvalues')
    for lam,h in ((E,U),(F,V)):
        require(lam!=1 and pow(lam,5,q)==1 and h[-1]==0 and any(h),'eigenvector')
        require(all((h[w]+lam*(h[x]-h[w])-h[y])%q==0 for w,x,y in R),'relations')
    print('K12n846 DT and flips OK. |H1| =',order,'eigenvalues',E,F)
    Z=powers(root,q)
    require(root!=one and Z[-1]==one,'cyclotomic root')
    for t in (t0,t1):
        require(t!=one and powers(t,r+1)[-1]==one,'nontrivial unit-circle point')
    for a,b,t in [(0,0,t0),(1,3,t1)]:
        k=nullity(R,Z,a,b,t)
        l=nullity(R,Z,a,b,t,True)
        require((k,l)==(2,2),('simple root failed',a,b,k,l))
        print((a,b),'at',t,'prime-field ranks',110-k,220-l)
    require(nullity(R,Z,0,0,t1)==0,'zero character at t1')
    print('(0,0) at t1 has rank 110')
    for d in range(1,q):
        partner=(-3*pow(d,-1,q))%q
        require((d*partner+3)%q==0,'pairing sign')
        for a,b,t in [(d,0,t0),(0,d,t0),(d,partner,t1)]:
            require(nullity(R,Z,a,b,t)==0,('unexpected zero',a,b,t))
    print('Full rank 110 for 1400/1400 axis and 700/700 paired evaluations.')
    print('PASS: all finite claims. The topological argument is in the proof.')

if __name__=='__main__':
    main()
