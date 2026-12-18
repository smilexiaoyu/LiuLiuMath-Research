from fractions import Fraction as Q
from itertools import groupby, product
from functools import lru_cache

def derivative(w):
    r=tuple(len(tuple(g)) for _,g in groupby(w))
    if any(x>2 for x in r): return None
    i=int(bool(r) and r[0]==1); j=len(r)-int(bool(r) and r[-1]==1)
    return r[i:j]

@lru_cache(None)
def smooth(w):
    if not w: return True
    d=derivative(w)
    return d is not None and len(d)<len(w) and smooth(d)

def P(w,first):
    return sum(((first if i%2==0 else 3-first,)*k for i,k in enumerate((1,)+w+(1,))),())

def words_to(n):
    level=[()]
    while level:
        yield from level
        level=[v for w in level if len(w)<n for i in (1,2)
               if len(v:=P(w,i))<n]

def atanh_interval(u,k):
    val=sum((2*u**(2*j+1)/(2*j+1) for j in range(k)),Q(0))
    return val,val+2*u**(2*k+1)/((2*k+1)*(1-u*u))

l,_=atanh_interval(Q(1,5),7); _,u=atanh_interval(Q(1,3),7)
for b,e in [(18750,163),(18800,162)]:
    delta=Q(e,10**10); q_upper=u/l+delta; assert q_upper<Q(171,100)
    t=Q(1,b); x=t*t
    # Independent of the manuscript Taylor remainder. For q<2 the
    # positive kth binomial coefficient of (1-t)^(-q) is <= k+1.
    # Remove the constant and exact quadratic terms; the tail starts at t^4.
    majorant=q_upper*(q_upper+1)*x/2 + x*x*(5-3*x)/(1-x)**2
    assert majorant < delta*l
    print('Numerical gate (independent binomial-tail enclosure):', b, e, 'PASS')
f=Q(13815783,27627163); assert (2*f-1)/3<Q(1,18800)
rows=list(words_to(17))
assert len(rows)==len(set(rows))
for n in range(18):
    actual=sum(smooth(w) for w in product((1,2),repeat=n))
    rhs=n+1+sum(max(0,n-len(w)-1) for w in rows)
    assert actual==rhs
    print('length',n,'all smooth words',actual)
# Exact inverse *first* moments as a rational spot check of one-bit lag.
level=[()]
def ordered_pair_moment(level):
    if not level: return Q(0)
    out=Q(0)
    for w in level:
        v=P(w,1); L=len(v)+4; d=v.count(2)-v.count(1); t=Q(abs(d),3*L)
        out+= Q(1,L)/(1-t*t)
    return Q(2,3)*out/len(level)
for h in range(8):
    children=[P(w,c) for w in level for c in (1,2)]
    grand=[P(w,c) for w in children for c in (1,2)]
    assert sum((Q(1,len(v)+4) for v in grand),Q(0))/len(grand)==ordered_pair_moment(level)
    for w in level:
        p1,p2=P(w,1),P(w,2)
        assert derivative(p1)==w==derivative(p2) and all(a+b==3 for a,b in zip(p1,p2))
    level=children
print('8 generations of exact negative first-moment identities: PASS')
print('Finite tests do not establish asymptotics or independently re-run the depth-33 cycle bound.')

