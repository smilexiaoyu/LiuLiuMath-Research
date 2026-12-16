#!/usr/bin/env python3
"""Exact, independent check of the Pentanacci witness; only Python integers.
This checks the address certificate and the separating carry. The geometry
and the topological obstruction are proved in the companion Lean sources.
Run as python3 replay.py. The proof of the bounds is in the note.
"""
from collections import deque
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O: this checker uses assertions.")

seed = (21211, 10789, 5487, 2791, 1421)
def step(v, b):
    return v[1:] + (2*v[0] - sum(v) - 2*b,)
def conv(x,y):
    out = [0]*(len(x) + len(y) - 1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            out[i+j] += a*b
    return out
# Filter: z_t - z_(t+1) - ... - z_(t+5) is 0 or 2.
f = [1,-1,-1,-1,-1,-1]
q = [-1,-1,-2,-4,6]
assert conv(f,q) == [-1,0,0,0,14,2,1,0,-2,-6]
assert min(sum(a*b for a,b in zip(q,bits)) for bits in product((0,2),repeat=5)) == -16
assert max(sum(a*b for a,b in zip(q,bits)) for bits in product((0,2),repeat=5)) == 12
# If M_0, the greatest absolute coordinate, is bigger than max(seed)
# it is attained at index >=5, so 14 M_0 <= 16 + 12 M_0, impossible.
# For t >= 0 we have 14 M_(t+4) <= 16 + M_t + 11 M_(t+4).
M = [max(seed)]
for _ in range(9): M.append((M[-1]+16)//3)
assert M[-1] == 9
print("Supremum bounds (stride 4):", M)
probes = [
    (36, (-843,1226,436,441,725)),
    (37, (81,-135,-133,34,263)),
    (37, (107,49,-338,-167,-336)),
    (40, (-111,102,-17,770,-565)),
]
def limits(k,g):
    assert k >= 36
    lo = hi = 0
    for _ in range(k):
        c = g[0]
        lo += 2*min(0,c)
        hi += 2*max(0,c)
        g = tuple(x+c for x in g[1:]+(0,))
    err = M[-1]*sum(map(abs,g))
    return lo-err,hi+err
boxes = [(g,*limits(k,g)) for k,g in probes]
print("Necessary interval tests:", boxes)
def allowed(v):
    return all(lo <= sum(a*b for a,b in zip(g,v)) <= hi for g,lo,hi in boxes)
root = (seed,0)
G = {}
todo = deque([root])
while todo:
    x = todo.popleft()
    if x in G: continue
    assert len(G)<1000
    v,r = x
    d = G[x] = {}
    for b in (0,1):
        if b and r==4: continue
        nxt = step(v,b)
        if not allowed(nxt): continue
        y = (nxt,(r+1)*b)
        d[str(b)] = y
        todo.append(y)
print("Reachable states:",len(G))
alive = set(G)
while True:
    nxt = {v for v in alive if any(w in alive for w in G[v].values())}
    if nxt == alive: break
    alive = nxt
print("Live states:",len(alive))
assert len(G)==40 and len(alive)==37
H = {v:{b:w for b,w in G[v].items() if w in alive} for v in alive}
assert len(H[root])==2
assert all(len(H[v])==1 for v in H if v!=root)
def trace(b):
    v=H[root][b]
    seen={}
    word=b
    while v not in seen:
        seen[v]=len(word)
        (c,v), = H[v].items()
        word+=c
    i=seen[v]
    assert (word[:i],word[i:])=={"0":("00001110111000110","01100"),"1":("1100100001011110","11000")}[b]
    print(f"{word[:i]}({word[i:]})^omega")
    return word[:i]+word[i:]*10
u,v=map(trace,"01")
assert (u[:10],v[:10])==("0000111011","1100100001")
carry=(0,)*5
values=[]
for a,b in zip(u[:10],v[:10]):
    carry=carry[1:]+(2*carry[0]-sum(carry)+int(a)-int(b),)
    values.append(min(sum(max(0,x) for x in carry),sum(max(0,-x) for x in carry)))
assert carry == (-1,1,1,0,-1)
assert max(values[:-1])==1 and values[-1]==2
print("Carry:",carry,"; hinge values:",values)
print("PASS")

