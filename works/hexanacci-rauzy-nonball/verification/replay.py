#!/usr/bin/env python3
"""Regenerate the complete Hexanacci residual graph using exact integers.

Inputs are the seed and filter coefficients (certificate.json), NOT the
Lean graph or any numerical approximations to a Perron eigenvalue.
"""
import argparse
import json
from pathlib import Path


def need(test, error):
    if not test:
        raise SystemExit("FAIL: " + str(error))


def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def dot(a, b):
    need(len(a) == len(b), "row dimension")
    return sum(x*y for x, y in zip(a, b))


def l1(a):
    return sum(abs(x) for x in a)


def scan(row, horizon):
    lower, upper = 0, 0
    for _ in range(horizon):
        a = row[0]
        lower += min(a, 0)
        upper += max(a, 0)
        row = tuple(a + v for v in row[1:]) + (a,)
    return lower, upper, l1(row)


def nu(v):
    return sum(max(0, x) for x in v) - max(0, sum(v))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--certificate", type=Path,
                   default=Path(__file__).with_name("certificate.json"))
    args = p.parse_args()
    c = json.loads(args.certificate.read_text(encoding="utf-8"))
    n, d, seed = c["alphabet"], c["denominator"], tuple(c["seed"])
    need((n, d, seed) == (6, 5, (-6453, -3253, -1638, -828, -418, -213)),
         "seed or order")
    f = [1] + [-1]*n
    conf = c["filter"]
    a, shift, q, cap = (conf[k] for k in ("pivot", "shift", "coef", "cap"))
    r = [-x for x in conv(q, f)]
    r[shift] += a
    forcing = max(d, n * max(map(abs, seed)))
    gap = a - l1(r)
    need(a > 0 and gap > 0 and l1(q)*forcing <= gap*cap, "boundedness filter")
    need((a, shift, l1(q), l1(r), forcing, cap) ==
         (262144, 192, 560364, 80, 38718, 82790), "printed bound data")
    print("Filter: pivot", a, "shift", shift, "||Q||_1", l1(q),
          "||R||_1", l1(r), "forcing bound", forcing, "scalar cap", cap)

    u = tuple(map(int, c["probeVector"]))
    need(len(u) == n, "probe generator dimension")
    probes = []
    for desc in c["probes"]:
        v = tuple(desc["mask"])
        k = desc["horizon"]
        g = tuple(sum(u)*x-dot(v, u) for x in v)
        lo, hi, tail = scan(g, k)
        need((lo, hi, tail) == tuple(map(int, desc["goldBand"])), "probe recurrence")
        probes.append((g, d*lo-cap*tail, d*hi+cap*tail))
    need(len(probes) == 5, "five tests")

    # Generate both transitions for each reachable state. A state stores
    # the full residual vector and the length of the terminal run of 1s.
    states = [(seed, 0)]
    state_id = {states[0]: 0}
    edges = []
    rejected = illegal = 0
    for vec, run in states:
        out = {}
        for bit in (0, 1):
            rr = run + 1 if bit else 0
            if rr >= n:
                illegal += 1
                continue
            nxt = vec[1:] + (2*vec[0]-sum(vec)-d*bit,)
            if not all(lo <= dot(g, nxt) <= hi for g, lo, hi in probes):
                rejected += 1
                continue
            state = (nxt, rr)
            if state not in state_id:
                state_id[state] = len(states)
                states.append(state)
                need(len(states) <= 10000, "nonterminating graph construction")
            out[bit] = state_id[state]
        edges.append(out)
    live = set(range(len(states)))
    while True:
        next_live = {v for v in live if any(j in live for j in edges[v].values())}
        if next_live == live:
            break
        live = next_live
    counts = (len(states), len(live), rejected, illegal)
    expect = c["expected"]
    need(counts == (36, 35, 35, 0) ==
         tuple(expect[x] for x in ("nodes","live","rejected","noLegal")), "graph census")
    print(f"Reachable: {len(states)}; live: {len(live)}; rejected transitions: {rejected}.")
    need({b for b,j in edges[0].items() if j in live} == {0,1}, "two initial branches")
    need(all(0 not in edges[i].values() for i in live), "no return to root")
    need(all(sum(j in live for j in edges[i].values()) == 1 for i in live-{0}),
         "unique live continuation off root")

    addresses = []
    for first in (0, 1):
        visited = {}
        word = ""
        j = 0
        while j not in visited:
            visited[j] = len(word)
            adv = [(b,i) for b,i in edges[j].items()
                   if i in live and (j != 0 or b == first)]
            need(len(adv) == 1, "deterministic lasso")
            b, j = adv[0]
            word += str(b)
        k = visited[j]
        addresses.append([word[:k],word[k:]])
        print(f"Address: {word[:k]}({word[k:]})^omega")
    need(addresses == expect["addresses"] ==
         [["00111011100010","001110"],["1110000011100110","001110"]], "exact lasso words")

    left, right = (a[0][:n] for a in addresses)
    need((left,right) == ("001110","111000"), "depth-six words")
    carry = (0,)*n
    hinges = [0]
    for a,b in zip(left,right):
        carry = carry[1:] + (2*carry[0]-sum(carry)+int(a)-int(b),)
        hinges.append(nu(carry))
    need(list(carry) == expect["carry"] == [-1,0,1,1,0,-1], "signed carry")
    need(hinges == expect["hinges"] == [0,0,0,1,1,1,2], "first strict cut")
    print(f"Carry: {carry}; short-step values by prefix: {hinges}.")
    print("PASS: exhaustive integer certificate (not a substitute for the topological argument).")


if __name__ == "__main__":
    main()

