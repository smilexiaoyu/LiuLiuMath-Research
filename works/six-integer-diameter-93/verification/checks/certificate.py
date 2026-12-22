# SPDX-License-Identifier: Apache-2.0
"""Standalone finite certificate and random-access generator for diameter 93.

    python3 -B Six-Integers-D93-Certificate.py
    python3 -B Six-Integers-D93-Certificate.py 500
    python3 -B Six-Integers-D93-Certificate.py 200 1000000000000000000

The first argument is a count, the second a starting index.  The proof uses
the finite checks in verify(), not any bound on the number of terms queried.
"""
from itertools import accumulate
from sys import argv

if not __debug__:
    raise RuntimeError("Run without -O, since verify() uses assertions.")

# Source of diameter 26.  The fixed point is prolongable on 15.
G = (3,4,11,10,2,0,6,7,5,1,3,11,1,11,9,0,10,0,9,8,10,6,2,6,0,6,3,9,10,3,2,9,10,9,6,3,2,3,10,9,2,3,9,6,0,6,10,6,2,4,3,0,2,0,3,1,11,1,9,11,7,5,6,0,10,2,1,8,9,6,4,0,5,4,9,11,4,11,7,9,0,3,1,11,9,0,3,5,1,8,1,3,8,7,0,8,6)
U = [0]
for g in G:
    z = min(78, U[-1] + (26-g)//12)
    U.append(z - int(0 < z < 78 and z % 3 == 0))

def child(a,r):
    return G[r] + 12*(min(U[r+1],3*a) - min(U[r],3*a))

def source(n):
    if not isinstance(n,int) or n < 0:
        raise ValueError("Expected a nonnegative index")
    digits = []
    while n:
        n,r = divmod(n,97)
        digits.append(r)
    a = 15
    for r in reversed(digits):
        a = child(a,r)
    return a

# Middle layer and its two reflected profiles.
S = (9,10,26,41,42,74,89,90,96,105,106,122,137,138,170,185,186,202)
Z = tuple(sum(s <= j for s in S) for j in range(241))
H = tuple(j-Z[j] for j in range(241))
L = tuple(42-Z[240-j] for j in range(241))

def F(a,b,t):
    j = 16*b+t
    return b + min(3*H[j],18*a+1+3*L[j])

def profile(a,b):
    return [F(a,b,t) for t in range(17)] + [
        F(a,b+1,0) if b<14 else 141+18*a
    ]

# Outer layer
DIGITS = "0201020301303201020302101312021230323010201312023"
B = tuple((0,1,10,14)[int(x)] for x in DIGITS)
T = tuple(B[:r].count(0) for r in range(50))
ALPHABET = {0,1,10,14,31,93}

def term(i):
    if not isinstance(i,int) or i < 0:
        raise ValueError("Expected a nonnegative index")
    q,r = divmod(i,49)
    if B[r]:
        return B[r]
    n,b = divmod(q,15)
    f = profile(source(n),b)
    return 31*(f[T[r]+1]-f[T[r]])

def cyclic_checks(w,m):
    n = len(w)
    p = tuple(accumulate(w*3,initial=0))
    count = 0
    for i in range(n):
        for h in range(1,n):
            assert (p[i]+p[i+2*h]-2*p[i+h]) % m
            count += 1
    return count

def verify():
    assert len(G)==97 and sum(G)==510
    assert (U[0],U[97])==(0,78)
    assert all(x in (0,78) or x%3 for x in U)
    assert child(15,0)==15
    for a in range(27):
        w = [child(a,r) for r in range(97)]
        assert min(w)>=0 and max(w)<=26
        h = list(accumulate(G,initial=0))
        assert list(accumulate(w,initial=0)) == [h[r]+12*min(U[r],3*a) for r in range(98)]
        assert sum(w)==510+36*a
    assert cyclic_checks(G,12)==9312
    assert len(B)==49 and sum(B)==270 and T[-1]==17
    assert cyclic_checks(B,31)==2352

    assert H[0]==0 and L[240]==42
    assert all(H[j]<=L[j] for j in range(27))
    assert all(H[j]-L[j]>=157 for j in range(214,241))
    g = [h-l for h,l in zip(H,L)]
    assert (g[27],g[213])==(0,156)
    assert all(y-x in (0,1) for x,y in zip(g,g[1:]))
    cnt = [0,0]
    for t in range(17):
        for b in range(15):
            for h in range(1,15):
                i,j,k = (16*((b+u*h)%15)+t for u in range(3))
                for bit,(V,ok) in enumerate(((H,max(i,j,k)<=213),(L,min(i,j,k)>=27))):
                    if ok:
                        assert (V[i]+V[k]-2*V[j]) % 6
                        cnt[bit] += 1
    assert cnt==[2460,2460]
    for a in range(27):
        assert F(a,0,0)==0
        for b in range(15):
            f = profile(a,b)
            assert all(y-x in (0,1,3) for x,y in zip(f,f[1:]))
            assert f[17]-f[16]==int(b<14)
            for t in range(17):
                j = 16*b+t
                if f[t]==b+3*H[j]:
                    assert j<=213
                else:
                    assert f[t]==b+18*a+1+3*L[j] and j>=27
    assert {term(i) for i in range(49)}==ALPHABET
    print("PASS. 9312 source phases, 2352 outer phases, 2460+2460 middle phases.")
    print("All 27 source letters and 15*17 transitions per letter checked.")
    print("First 49 terms realize",sorted(ALPHABET),"of diameter 93.")

if __name__=="__main__":
    verify()
    if len(argv)>1:
        count = int(argv[1])
        start = int(argv[2]) if len(argv)>2 else 0
        print(*map(term,range(start,start+count)))
