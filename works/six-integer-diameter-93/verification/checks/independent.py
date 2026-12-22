# SPDX-License-Identifier: Apache-2.0
"""Self-contained D93 certificate. Run python3 -B Six-Integers-D93-Independent-Audit.py.
No external data or imports. term(i) returns the zero-based i-th letter.
"""
if not __debug__:
    raise RuntimeError('Run Python without -O')

def prefixes(xs):
    s = [0]
    for x in xs:
        s.append(s[-1] + x)
    return s

def differences(s):
    return [y-x for x,y in zip(s,s[1:])]

# Both periodic phases are checked as *drifting prefixes*, including wraps.
def check_period(word, modulus):
    s = prefixes(word)
    q = len(word)
    def p(i):
        n,r = divmod(i,q)
        return n*s[q]+s[r]
    for i in range(q):
        for h in range(1,q):
            assert (p(i)+p(i+2*h)-2*p(i+h)) % modulus, (q,i,h)
    return q*(q-1)

# Reconstruct the complete source substitution from its 8 orbit labels.
orbit = {0:0}
v = 1
for k in range(96):
    assert v not in orbit
    orbit[v] = (1,2,4,5,7,8,10,11)[k%8]
    v = (5*v)%97
assert v == 1 and len(orbit) == 97
G = [(6+5*(orbit[(i+15)%97]-orbit[(i+14)%97]))%12 for i in range(97)]
U = [0]
for g in G:
    allowed = [u for u in range(U[-1],79)
               if g+12*(u-U[-1]) <= 26 and (u in (0,78) or u%3)]
    U.append(max(allowed))
A = set(range(27))-{19}
phi = [differences([s+12*min(u,3*x) for s,u in zip(prefixes(G),U)])
       for x in range(27)]

# Outer ring and Z data.  Each listed index contributes one unit from
# this index onward.  Missing tracks are omitted, with no sentinel.
ring = [(0,1,10,14)[int(c)] for c in
        '0201020301303201020302101312021230323010201312023']
hits = (9,10,26,41,42,74,89,90,96,105,106,122,137,138,170,185,186,202)
Z = [sum(i <= j for i in hits) for j in range(214)]
tracks = ({j:j-z for j,z in enumerate(Z)},
          {240-j:42-z for j,z in enumerate(Z)})

def build(x):
    f = []
    for m in range(255):
        b,t = divmod(m,17)
        j = m-b
        choices = [3*y[j]+e*(1+18*x) for e,y in enumerate(tracks) if j in y]
        assert choices and len(choices) == len(set(choices))
        a = min(choices)
        e = a%3
        assert e in (0,1) and a == 3*tracks[e][16*b+t]+e*(1+18*x)
        f.append(b+a)
    f.append(141+18*x)
    d = differences(f)
    assert f[0] == 0 and set(d) == {0,1,3}
    assert d[16::17] == [1]*14+[0]
    slots = iter(d)
    row = [a if a else 31*next(slots) for a in ring*15]
    assert next(slots,None) is None
    return f,row

rows = {x:build(x) for x in sorted(A)}

def term(i):
    if type(i) is not int or i < 0:
        raise ValueError('a nonnegative integer is required')
    n,r = divmod(i,735)
    digits = []
    while n:
        n,s = divmod(n,97)
        digits.append(s)
    x = 15
    for s in reversed(digits):
        x = phi[x][s]
    return rows[x][1][r]

def verify():
    assert sum(G) == 510 and U[0] == 0 and U[-1] == 78
    assert all(u in (0,78) or u%3 for u in U)
    assert phi[15][0] == 15
    for x,row in enumerate(phi):
        assert len(row) == 97 and set(row) <= A and sum(row) == 510+36*x
        for r,p in enumerate(prefixes(row)):
            assert p == sum(G[:r])+12*min(U[r],3*x)
    reachable = {15}
    for _ in range(2):
        reachable.update({u for x in reachable for u in phi[x]})
    assert reachable == A
    print('Source 27 x 97, reachable',len(A),'mod 12 tests',check_period(G,12))
    for bits in range(8):
        u,v,w = [(bits>>k)&1 for k in range(3)]
        assert ((u+w-2*v)%3 == 0) == (u == v == w)

    assert len(ring) == 49 and ring.count(0) == 17 and sum(ring) == 270
    print('Ring 49, 17 slots, mod 31 tests',check_period(ring,31))
    assert Z[0] == 0 and Z[-1] == 18 and set(differences(Z)) == {0,1}
    assert set(tracks[0]) | set(tracks[1]) == set(range(241))
    # Distinct ordered endpoints give all nonzero steps since 2*8 = 1 mod 15.
    for e,y in enumerate(tracks):
        count = 0
        for t in range(17):
            phase = {b:y[16*b+t]%6 for b in range(15) if 16*b+t in y}
            for u in phase:
                for w in phase:
                    v = (8*(u+w))%15
                    if u != w and v in phase:
                        assert (phase[u]+phase[w]-2*phase[v])%6, (e,t,u,v,w)
                        count += 1
        assert count == 2460
        print('Track',e,'mod 6 tests',count)
    checks = 0
    for x,(f,row) in rows.items():
        assert len(row) == 735 and sum(row) == 8421+558*x
        assert set(row) == {0,1,10,14,31,93}
        s = prefixes(row)
        for b in range(15):
            for r in range(50):
                t = ring[:r].count(0)
                p = 270*b+sum(ring[:r])+31*f[17*b+t]
                assert p == s[49*b+r], (x,b,r)
                checks += 1
    assert [term(i) for i in range(735)] == rows[15][1]
    print('Output 26 x 735, prefix checks with seams',checks)
    print('PASS, each row has alphabet 0 1 10 14 31 93')

if __name__ == '__main__':
    verify()
