#!/usr/bin/env python3
"""Recompute the finite inputs to the classical n-bonacci classification.

No floats, third-party modules, network access, or external truth predicates.
This verifies data, not the manuscript's infinite-order and topology arguments.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import re


def need(ok, message):
    if not ok:
        raise ValueError(message)


def l1(v):
    return sum(map(abs, v))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def advance(v):
    return (sum(v), *v[:-1])


def carry(v, digit):
    return (*v[1:], v[0] - sum(v[1:]) + digit)


def power(v, m):
    for _ in range(m):
        v = advance(v)
    return v


def count(word, n):
    v = (0,) * n
    for d in reversed(word):
        v = advance(v)
        v = (v[0] + int(d), *v[1:])
    return v


def signed_carry(left, right, n):
    v = (0,) * n
    for a, b in zip(left, right, strict=True):
        v = carry(v, int(a) - int(b))
    return v


def hinge(v):
    return min(sum(max(0, z) for z in v), sum(max(0, -z) for z in v))


def parse_ints(s):
    return [int(x) for x in re.findall(r"-?\d+", s)]


def source_data(source):
    """Read only the named, fixed-grammar data declarations, never execute Lean."""
    all_data = []
    for n in range(5, 10):
        graph = (source / f"SourcesLow{n}.lean").read_text(encoding="utf-8")
        cert = (source / f"LowSourcesCase{n}.lean").read_text(encoding="utf-8")
        start = re.search(rf'def low{n} : LowCase := ⟨(\d+), (\d+), bits "([01]+)", bits "([01]+)",\s*(\d+),\s*\[([^\]]+)\],\s*#\[', graph)
        stop = graph.index("]⟩", start.end())
        rows = [(parse_ints(a), int(b), int(c), int(d), int(e)) for a, b, c, d, e in
                re.findall(r"⟨(\[[^\]]+\]),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩", graph[start.end():stop])]
        u = parse_ints(re.search(rf"def u{n} : Row := (\[[^\]]+\])", cert)[1])
        pd = re.findall(rf"def p{n}_(\d+) : Probe := ⟨signedRow u{n} (\[[^\]]+\]),\s*(\d+),\s*⟨(-?\d+),\s*(-?\d+),\s*(-?\d+)⟩⟩", cert)
        probe = {int(i): (parse_ints(d), int(k), [int(l), int(h), int(e)]) for i, d, k, l, h, e in pd}
        c = re.search(rf"def cert{n} : Certificate := ⟨(\d+),\s*(\d+),\s*(\[[^\]]+\]),\s*(\d+),\s*#\[([^\]]+)\],\s*#\[([^\]]+)\]⟩", cert)
        order = [int(i) for i in re.findall(rf"p{n}_(\d+)", c[5])]
        labels = [[int(a), int(b)] for a, b in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", c[6])]
        need(int(start[1]) == n and len(labels) == len(rows), "source grammar")
        all_data.append(dict(n=n, denominator=int(start[2]), head=start[3], period=start[4],
                             depth=int(start[5]), expected=re.findall(r'bits "([01]+)"', start[6]),
                             rows=rows, probe_seed=u, probes=[probe[k] for k in order],
                             alpha=int(c[1]), shift=int(c[2]), filter=parse_ints(c[3]),
                             bound=int(c[4]), labels=labels))
    return all_data


def verify_low(data):
    n, d, h = [data[k] for k in ("n", "denominator", "depth")]
    alpha, shift, q, b = [data[k] for k in ("alpha", "shift", "filter", "bound")]
    rows, labels = data["rows"], data["labels"]
    need(d > 0 and len(rows) == len(labels) and len(rows) > 0, "low domain")
    head, period = data["head"], data["period"]
    need("1" * n not in head + period * (n + 1), "marked word is legal")
    v0 = tuple(rows[0][0])
    v = sub(v0, tuple(d * x for x in count(head, n)))
    rhs = tuple(d * x for x in power(count(period, n), len(head)))
    need(sub(v, power(v, len(period))) == rhs, "marked point identity")

    # (alpha S^shift - qf) is obtained by its full integer convolution.
    res = [0] * max(shift + 1, len(q) + n)
    res[shift] = alpha
    for i, qi in enumerate(q):
        res[i] -= qi
        for j in range(1, n + 1):
            res[i+j] += qi
    gap = alpha - l1(res)
    b_source = max(d, n * max(map(abs, v0)))
    b_geometry = l1(v0) + d + 2 * d * n * 2**n
    need(gap > 0 and l1(q) * b_source <= gap * b and b_geometry <= b, "global bound")

    probes, seed = [], data["probe_seed"]
    for v, k, expected in data["probes"]:
        row = [sum(seed) * t - dot(v, seed) for t in v]
        cur = row[:]
        lower = upper = 0
        for _ in range(k):
            a, *tail = cur
            lower += min(a, 0)
            upper += max(a, 0)
            cur = [x + a for x in tail] + [a]
        err = l1(cur)
        need([lower, upper, err] == expected, "probe finite support")
        probes.append((row, d * lower - b * err, d * upper + b * err))

    allowed, rejected = 0, 0
    for i, (v, run, z, o, rank) in enumerate(rows):
        need(len(v) == n and 0 <= run < n and rank >= 0, "valid row size/parameters")
        valid_edges = []
        for digit, edge in enumerate((z, o)):
            next_run = run + 1 if digit else 0
            next_v = carry(v, -digit * d)
            if edge:
                need(0 < edge <= len(rows), "edge index")
                w, k, _, _, r = rows[edge-1]
                need(tuple(w) == next_v and next_run == k < n, "forward labeled edge")
                if rank:
                    need(0 < r < rank, "positive rank must descend in positive ranks")
                valid_edges.append(r)
                allowed += 1
            elif next_run < n:
                probe_idx = labels[i][digit]
                need(0 <= probe_idx < len(probes), "probe index")
                row, lower, upper = probes[probe_idx]
                value = dot(row, next_v)
                need(value < lower or value > upper, "strict missing-edge exclusion")
                rejected += 1
        if not rank:
            need(0 in valid_edges, "zero rank must admit a zero-rank successor")

    seen, active = {0}, {0}
    while active:
        next_active = {q-1 for i in active for q in rows[i][2:4] if q} - seen
        seen |= next_active
        active = next_active
    need(len(seen) == len(rows), "unreachable extra rows")

    prefixes = [(0, "")]
    for _ in range(h):
        prefixes = [(q-1, w+str(a)) for i, w in prefixes
                    for a, q in enumerate(rows[i][2:4]) if q and rows[q-1][4] == 0]
    words = sorted(w for _, w in prefixes)
    need(len(words) == len(set(words)) and words == sorted(data["expected"]), "exact live prefixes")
    need(set(w[0] for w in words) == {"0", "1"}, "both first-digit groups")
    need(all(hinge(signed_carry(a, b, n)) == 2 for a in words for b in words if a[0] != b[0]),
         "cut certificate")
    return dict(order=n, rows=len(rows), live_rows=sum(v[4] == 0 for v in rows),
                accepted_edges=allowed, excluded_edges=rejected, cut=h,
                filter_gap=gap, geometry_cap=b_geometry, verified_cap=b, prefixes=words)


def integral_inverse_system(n, r):
    cols = []
    for j in range(n):
        v = tuple(int(i == j) for i in range(n))
        cols.append(sub(v, power(v, r)))
    aug = [[Q(cols[j][i]) for j in range(n)] + [Q(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        j = next(k for k in range(i, n) if aug[k][i])
        aug[i], aug[j] = aug[j], aug[i]
        s = aug[i][i]
        aug[i] = [x/s for x in aug[i]]
        for j in range(n):
            if j != i:
                aug[j] = list(sub(aug[j], [aug[j][i] * x for x in aug[i]]))
    return tuple(tuple(v[n:]) for v in aug)


def template(p, common, kind):
    a = common | ({4} if kind == 0 else {5})
    b = common | (set() if kind == 0 else {3, 4})
    return tuple(int(i in half) for half in (a, b) for i in range(p))


def canonical(n):
    p = n - 1
    u = "0001111" + "0"*(n-7) + "10010111" + "0"*(n-8) + "1110"
    z = "111100000" + "1"*(n-7) + "01001010" + "1"*(n-10) + "0001"
    return (tuple(map(int, u)), tuple(map(int, z)),
            template(p, {5,p-3,p-2}, 0), template(p, {0,1,p-1}, 0))


def verify_base(n):
    p, L = n-1, 2*n+4
    t = L+3
    u,z,a,b = canonical(n)
    inv = integral_inverse_system(n, 2*p)
    unit = (1,) + (0,)*(n-1)
    weights = [sum(power(unit,j)) for j in range(t+1)]
    hits = set()
    integral = total = 0
    for kind in (0, 1):
        banned = {4} if kind == 0 else {3,4,5}
        for ii in combinations(sorted(set(range(p))-banned), 3-kind):
            total += 1
            d = template(p, set(ii), kind)
            rhs = sub(count(d, n), count(a, n))
            q = tuple(dot(row, rhs) for row in inv)
            need(sub(q, power(q,2*p)) == rhs, "periodic linear system")
            int_q = all(x.denominator == 1 for x in q)
            need(int_q == ((sum(ii)+4*kind) % p == 0), "exact integral template test")
            if not int_q:
                continue
            integral += 1
            q = tuple(map(int,q))
            target = add(count(u,n),power(sub(count(d[:3],n),q),L))
            rank = sum(target)
            if not 0 <= rank < weights[t]:
                continue
            words = [0]*t
            for j in range(t-1,-1,-1):
                if rank >= weights[j]:
                    words[j] = 1
                    rank -= weights[j]
            if rank or count(words,n) != target:
                continue
            rotated = d[3:]+d[:3]
            if "1"*n not in "".join(map(str,tuple(words)+rotated*(n+1))):
                hits.add((tuple(words),d))
    need(hits == {(u+a[:3],a),(z+b[:3],b)}, "two exact canonical addresses")
    c = signed_carry(u[:8],z[:8],n)
    need(c == (0,)*(n-8)+(-1,0,0,1,1,0,0,-1) and hinge(c)==2, "short high-order cut")
    return dict(order=n, templates=total, integral_offsets=integral, reached=len(hits), cut=8)


def convex_local_audit():
    # Eight columns and the leftmost predecessor bit. This is a supplementary
    # bounded check of the flat-column conclusion, not a substitute for descent.
    hits = 0
    for u in product((0,1), repeat=9):
        for v in product((0,1), repeat=8):
            c = [2*u[j+1]-u[j]+v[j] for j in range(8)]
            if any(c[j]-2*c[j-1]+c[j-2] not in (0,1) for j in range(2,8)):
                continue
            hits += 1
            need(c[3]==c[4]==c[5] and u[5]==u[6] and v[4]==v[5],
                 "flat three columns and deleted bit copies")
    return hits


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, help="read LowSources declarations under this directory")
    p.add_argument("--data", type=Path, default=Path(__file__).with_name("low-order-data.json"))
    p.add_argument("--export", type=Path)
    args=p.parse_args()
    d=source_data(args.source) if args.source else json.loads(args.data.read_text())
    need([e["n"] for e in d] == list(range(5,10)), "low orders exactly 5--9")
    result=dict(low=[verify_low(x) for x in d], finite_high=[verify_base(n) for n in range(10,17)],
                convex_local_checks=convex_local_audit())
    if args.export:
        args.export.write_text(json.dumps(d, separators=(",",":"))+"\n",encoding="utf-8")
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
