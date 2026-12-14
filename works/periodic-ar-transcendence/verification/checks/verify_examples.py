#!/usr/bin/env python3
"""Exact finite checks for the periodic Arnoux--Rauzy audit.

These checks verify conventions, polynomial identities and real mismatch
locations. They are not a proof about infinite words or transcendence.
Run: python3 checks/verify_examples.py
Only the Python standard library is required.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, deque
from fractions import Fraction as F
from pathlib import Path


class Gaussian:
    def __init__(self, re=0, im=0):
        self.re, self.im = F(re), F(im)

    def __add__(self, other):
        if not isinstance(other, Gaussian):
            other = Gaussian(other)
        return Gaussian(self.re + other.re, self.im + other.im)

    __radd__ = __add__

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def __sub__(self, other):
        return self + (-other if isinstance(other, Gaussian) else -Gaussian(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Gaussian):
            other = Gaussian(other)
        return Gaussian(self.re * other.re - self.im * other.im,
                        self.re * other.im + self.im * other.re)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Gaussian):
            other = Gaussian(other)
        norm = other.re**2 + other.im**2
        assert norm != 0
        return self * Gaussian(other.re / norm, -other.im / norm)

    def __pow__(self, n):
        if n < 0:
            return (Gaussian(1) / self) ** (-n)
        ans, v = Gaussian(1), self
        while n:
            if n & 1:
                ans = ans * v
            v = v * v
            n //= 2
        return ans

    def __eq__(self, other):
        if not isinstance(other, Gaussian):
            other = Gaussian(other)
        return self.re == other.re and self.im == other.im

    def small_json(self):
        return [str(self.re), str(self.im)]


def left(c, word):
    return ''.join(x if x == c else c + x for x in word)


def direct_image(period, word):
    for c in reversed(period):
        word = left(c, word)
    return word


def morph(images, word):
    return ''.join(images[c] for c in word)


def iterate(images, word, n):
    for _ in range(n):
        word = morph(images, word)
    return word


def poly(word, digits):
    return [digits[c] for c in word]


def evaluate(coefficients, t):
    value = Gaussian(0)
    for c in reversed(coefficients):
        value = value * t + c
    return value


def shift_sub(p, k):
    """Coefficient vector of (1 - X^k) p."""
    out = [0] * (len(p) + k)
    for j, a in enumerate(p):
        out[j] += a
        out[j + k] -= a
    return out


def subtract(p, q):
    out = [0] * max(len(p), len(q))
    for j, a in enumerate(p):
        out[j] += a
    for j, a in enumerate(q):
        out[j] -= a
    return out


def balanced_factors(x, y):
    assert len(x) == len(y) and Counter(x) == Counter(y)
    delta, start, out = Counter(), 0, []
    for j, (a, b) in enumerate(zip(x, y)):
        delta[a] += 1
        delta[b] -= 1
        if all(v == 0 for v in delta.values()):
            out.append((x[start:j + 1], y[start:j + 1]))
            start = j + 1
    assert start == len(x)
    return out


def seed_pairs(alphabet, a):
    return [(a, a)] + [(a + b, b + a) for b in alphabet if b != a]


def closure(images, alphabet, a):
    seeds = seed_pairs(alphabet, a)
    seen, pending, subst = set(seeds), deque(seeds), {}
    while pending:
        pair = pending.popleft()
        image = balanced_factors(morph(images, pair[0]), morph(images, pair[1]))
        assert image[0] == (a, a)
        subst[pair] = image
        for q in image:
            if q not in seen:
                seen.add(q)
                pending.append(q)
                assert len(seen) < 20000, 'finite check cutoff, not a termination claim'
    return seen, subst


def substitute_pairs(subst, word, n):
    for _ in range(n):
        word = [child for pair in word for child in subst[pair]]
    return word


def check_case(period, digits, beta, label):
    alphabet = sorted(set(period))
    a = period[0]
    t = Gaussian(1) / beta
    images = {b: direct_image(period, b) for b in alphabet}
    running = {b: b for b in alphabet}
    formula_checks = 0
    for step, c in enumerate(period * 2):
        before = running.copy()
        z = {b: evaluate(poly(before[b], digits), t) / (1 - t**len(before[b]))
             for b in alphabet}
        assert any(z[b] != z[a] for b in alphabet)
        running = {b: before[b] if b == c else before[c] + before[b]
                   for b in alphabet}
        for b in alphabet:
            if b == c:
                continue
            m, n = len(before[c]), len(before[b])
            pc, pi = poly(before[c], digits), poly(before[b], digits)
            joined = poly(running[b], digits)
            lhs_num = subtract(shift_sub(joined, m), shift_sub(pc, m + n))
            rhs_num = [0] * m + subtract(shift_sub(pi, m), shift_sub(pc, n))
            assert all(v == 0 for v in subtract(lhs_num, rhs_num))
            lhs = evaluate(joined, t) / (1 - t**(m + n)) - z[c]
            rhs = t**m * (1 - t**n) / (1 - t**(m + n)) * (z[b] - z[c])
            assert lhs == rhs
            formula_checks += 1
        if (step + 1) % len(period) == 0:
            depth = (step + 1) // len(period)
            assert running == {b: iterate(images, b, depth) for b in alphabet}

    # The AA occurrence is at the boundary phi(a)|phi(u_1).
    u = a
    while len(u) < 200000:
        nxt = morph(images, u)
        assert nxt.startswith(u)
        u = nxt
    aa_at = len(images[a]) - 1
    assert u[aa_at:aa_at + 2] == a + a
    assert all(images[b].startswith(a) and images[b].endswith(b) for b in alphabet)

    # u=L_a(v), v=(L_a2 ... L_ar)(u), using an independently generated prefix.
    v = direct_image(period[1:], u[:100])
    assert u.startswith(left(a, v))
    w = [(a, a) if b == a else (a + b, b + a) for b in v]
    assert balanced_factors(''.join(p[0] for p in w), ''.join(p[1] for p in w)) == w
    assert ''.join(p[0] for p in w) == u[:sum(len(p[0]) for p in w)]
    assert ''.join(p[1] for p in w) == u[1:1 + sum(len(p[1]) for p in w)]

    pairs, pair_subst = closure(images, alphabet, a)
    n0 = 1
    wn0 = substitute_pairs(pair_subst, w[:30], n0)
    mismatch_records = []
    for depth in [1, 2]:
        shift = len(iterate(images, a, depth + n0))
        pos, records, entire_top, entire_bottom = 0, [], [], []
        for q in wn0[:90]:
            x, y = iterate(images, q[0], depth), iterate(images, q[1], depth)
            assert len(x) == len(y)
            entire_top.append(x)
            entire_bottom.append(y)
            if q[0] != q[1]:
                idx = [j for j, (c, d) in enumerate(zip(x, y)) if c != d]
                assert idx, 'injectivity: a symbolic mismatch persists'
                lo, hi = pos + idx[0], pos + idx[-1]
                assert idx[0] >= len(iterate(images, a, depth - 1))
                diff = [digits[c] - digits[d] for c, d in zip(x, y)]
                full_value = evaluate(diff, t)
                trimmed = evaluate(diff[idx[0]:idx[-1] + 1], t) * t**idx[0]
                assert full_value == trimmed
                records.append({'pair':list(q),'lo':lo,'hi':hi,
                                'nonzero_at_beta':full_value != 0})
            pos += len(x)
        top, bottom = ''.join(entire_top), ''.join(entire_bottom)
        assert top == u[:len(top)]
        assert bottom == u[shift:shift + len(bottom)]
        intervals = [(r['lo'], r['hi']) for r in records]
        covered = set(j for lo, hi in intervals for j in range(lo, hi + 1))
        assert all(j in covered for j, (c,d) in enumerate(zip(top,bottom)) if c != d)
        same_pair = {}
        witness = None
        for j,r in enumerate(records, 1):
            if r['nonzero_at_beta']:
                key = tuple(r['pair'])
                if key in same_pair:
                    witness = [same_pair[key], j]
                    break
                same_pair[key] = j
        assert witness is not None
        seed_nonzero = []
        for b in alphabet:
            if b == a:
                continue
            x = iterate(images, a+b, depth+n0)
            y = iterate(images, b+a, depth+n0)
            value = evaluate([digits[c]-digits[d] for c,d in zip(x,y)],t)
            if value != 0:
                seed_nonzero.append(b)
        assert seed_nonzero
        mismatch_records.append({'future_depth':depth,'shift':shift,
            'comparison_length':len(top),'intervals_checked':len(records),
            'first_intervals':records[:6], 'same_pair_two_nonzero_indices':witness,
            'nonzero_seed_letters':seed_nonzero,
            'min_gap':min([records[0]['lo']] + [q['lo']-p['hi'] for p,q in zip(records,records[1:])])})

    matrix = [[images[b].count(c) for b in alphabet] for c in alphabet]
    # Bareiss determinant: integer arithmetic, no symbolic/numeric dependencies.
    m = [row[:] for row in matrix]
    den = 1
    for k in range(len(m)-1):
        assert m[k][k] != 0
        for i in range(k+1,len(m)):
            for j in range(k+1,len(m)):
                m[i][j] = (m[i][j]*m[k][k]-m[i][k]*m[k][j])//den
        den=m[k][k]
    determinant=m[-1][-1]
    assert determinant == 1
    return {'label':label,'period':period,'digits':digits,'beta':beta.small_json(),
            'images':images,'incidence_matrix_columns':matrix,'determinant':determinant,
            'aa_first_checked_boundary_zero_based':aa_at,
            'aa_first_occurrence_zero_based':u.index(a+a),
            'finite_prefix_sha256':hashlib.sha256(u[:200000].encode()).hexdigest(),
            'right_composition_identity_checks':formula_checks,
            'closed_balanced_pair_alphabet_size':len(pairs),
            'finite_mismatch_records':mismatch_records}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',default='checks/verification.json')
    args=parser.parse_args()
    cases=[
        ('012',{'0':0,'1':1,'2':2},Gaussian(2),'012, usual coding, beta=2'),
        ('0012',{'0':-2,'1':1,'2':4},Gaussian(1,1),'0012, negative digits, beta=1+i'),
        ('0123',{'0':0,'1':1,'2':2,'3':3},Gaussian(1,1),'four letters, beta=1+i'),
        ('012',{'0':0,'1':0,'2':1},Gaussian(1,1),'noninjective coding, beta=1+i')]
    out={'status':'passed','scope':'Finite exact checks only; not proof of the infinite-word theorem.',
         'python_arithmetic':'integers and fractions.Fraction, exact Gaussian rationals',
         'cases':[check_case(*case) for case in cases]}
    path=Path(args.output)
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
    for c in out['cases']:
        print(f"PASS {c['label']}: pairs={c['closed_balanced_pair_alphabet_size']}, "
              f"AA@{c['aa_first_occurrence_zero_based']}, identities={c['right_composition_identity_checks']}")
    print('Saved',path)


if __name__=='__main__':
    main()
