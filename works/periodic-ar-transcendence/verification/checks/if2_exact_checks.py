#!/usr/bin/env python3
"""Finite, exact checks of Interface 2; not a proof for infinite words.

Run: python3 checks/if2_exact_checks.py --output checks/if2_exact_results.json
Only Python's standard library is required. Gaussian rationals are exact.
"""
from __future__ import annotations

import argparse
import json
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


@dataclass(frozen=True)
class Qi:
    re: Fraction = Fraction(0)
    im: Fraction = Fraction(0)

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Qi) else Qi(Fraction(x))

    def __add__(self, x):
        x = self.coerce(x)
        return Qi(self.re + x.re, self.im + x.im)

    __radd__ = __add__

    def __neg__(self):
        return Qi(-self.re, -self.im)

    def __sub__(self, x):
        return self + -self.coerce(x)

    def __rsub__(self, x):
        return self.coerce(x) + -self

    def __mul__(self, x):
        x = self.coerce(x)
        return Qi(self.re*x.re-self.im*x.im,
                  self.re*x.im+self.im*x.re)

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = self.coerce(x)
        den = x.re*x.re+x.im*x.im
        assert den
        return self * Qi(x.re/den, -x.im/den)

    def __pow__(self, n):
        assert n >= 0
        out, x = Qi(Fraction(1)), self
        while n:
            if n & 1:
                out = out*x
            x = x*x
            n >>= 1
        return out

    def nonzero(self):
        return bool(self.re or self.im)

    def json(self):
        return {"real": str(self.re), "imaginary": str(self.im)}


def compose_directive(period):
    alphabet = sorted(set(period))
    words = {a: a for a in alphabet}
    for c in period:
        old = words
        words = {i: old[i] if i == c else old[c]+old[i]
                 for i in alphabet}
    return words


def morph(words, x):
    return ''.join(words[c] for c in x)


def image_power(words, x, n):
    for _ in range(n):
        x = morph(words, x)
    return x


def fixed_prefix(words, first, length):
    x = first
    while len(x) < length:
        y = morph(words, x)
        assert y.startswith(x)
        x = y[:length]
    return x


def split_balanced(x, y, alphabet):
    assert len(x) == len(y)
    count = {c: 0 for c in alphabet}
    out, start = [], 0
    for end, (a, b) in enumerate(zip(x, y), 1):
        count[a] += 1
        count[b] -= 1
        if not any(count.values()):
            out.append((x[start:end], y[start:end]))
            start = end
    assert start == len(x)
    return tuple(out)


def closed_pairs(words, first):
    alphabet = sorted(words)
    seeds = [(first, first)] + [(first+b, b+first)
                               for b in alphabet if b != first]
    seen, pending = set(seeds), deque(seeds)
    lift = {}
    while pending:
        p = pending.popleft()
        result = split_balanced(morph(words, p[0]), morph(words, p[1]),
                                alphabet)
        lift[p] = result
        assert result[0] == (first, first)
        for q in result:
            if q not in seen:
                seen.add(q)
                pending.append(q)
        assert len(seen) < 10000, 'finite check resource guard'
    return tuple(seeds), seen, lift


def check_case(period, digits, base):
    alphabet = sorted(set(period))
    first = period[0]
    coding = dict(zip(alphabet, digits))
    assert len(set(digits)) > 1
    t = Qi(Fraction(1, 2)) if base == '2' else Qi(Fraction(1, 2), Fraction(-1, 2))

    @lru_cache(maxsize=None)
    def P(x):
        out = Qi()
        for c in reversed(x):
            out = out*t+coding[c]
        return out

    def Z(x):
        return P(x)/(1-t**len(x))

    words = {a: a for a in alphabet}
    identity_count = 0
    for c in period*2:
        old = words
        words = {i: old[i] if i == c else old[c]+old[i] for i in alphabet}
        for i in alphabet:
            if i == c:
                continue
            m, q = len(old[c]), len(old[i])
            factor = (t**m)*(1-t**q)/(1-t**(m+q))
            assert factor.nonzero()
            assert Z(words[i])-Z(words[c]) == factor*(Z(old[i])-Z(old[c]))
            identity_count += 1
        assert len({Z(x) for x in words.values()}) > 1

    words = compose_directive(period)
    psi = {c: c for c in alphabet}
    for c in period[1:]:
        old = psi
        psi = {i: old[i] if i == c else old[c]+old[i] for i in alphabet}
    seeds, gamma, lift = closed_pairs(words, first)
    u0 = fixed_prefix(words, first, 4096)
    assert first+first in u0
    v = morph(psi, u0)[:64]
    w = [(first, first) if b == first else (first+b, b+first) for b in v]
    top0, bottom0 = ''.join(p[0] for p in w), ''.join(p[1] for p in w)
    assert top0 == u0[:len(top0)]
    assert bottom0 == u0[1:len(bottom0)+1]
    N = 1
    wN = [q for p in w for q in lift[p]]
    levels = []
    for n in (1, 2):
        expanded = {p: (image_power(words, p[0], n),
                        image_power(words, p[1], n)) for p in set(wN)}
        top = ''.join(expanded[p][0] for p in wN)
        bottom = ''.join(expanded[p][1] for p in wN)
        shift = len(image_power(words, first, n+N))
        u = fixed_prefix(words, first, len(top)+shift)
        assert top == u[:len(top)]
        assert bottom == u[shift:shift+len(bottom)]
        min_gap = len(image_power(words, first, n-1))
        intervals, nonzero, offset = [], [], 0
        diffs = {p: P(x)-P(y) for p, (x, y) in expanded.items()}
        previous_right = 0
        for p in wN:
            x, y = expanded[p]
            assert len(x) == len(y)
            if p[0] == p[1]:
                assert x == y
            else:
                assert p[0][-1] != p[1][-1]
                assert x[-1] != y[-1]
                prefix = next(i for i, (a, b) in enumerate(zip(x, y)) if a != b)
                assert prefix >= min_gap
                left, right = offset+prefix, offset+len(x)-1
                assert left-previous_right >= min_gap
                assert left <= right
                assert u[right] != u[shift+right]
                assert u[offset:left] == u[shift+offset:shift+left]
                local_value = P(u[shift+left:shift+right+1])-P(u[left:right+1])
                assert (t**prefix)*local_value == -diffs[p]
                intervals.append((left, right, p))
                if diffs[p].nonzero():
                    nonzero.append((len(intervals), left, right, p))
                previous_right = right
            offset += len(x)
        assert nonzero
        pstar = nonzero[0][3]
        repeated = [q for q in nonzero if q[3] == pstar]
        assert len(repeated) >= 2
        # The invariant applied before splitting must find a genuine seed.
        anchor_values = []
        for b in alphabet:
            if b == first:
                continue
            A = image_power(words, first, n+N)
            B = image_power(words, b, n+N)
            value = P(A+B)-P(B+A)
            assert value == (1-t**len(A))*(1-t**len(B))*(Z(A)-Z(B))
            anchor_values.append(value.nonzero())
        assert any(anchor_values)
        levels.append({
            'n': n, 'density_layer_N': N, 'actual_shift': shift,
            'checked_prefix_length': len(top), 'interval_count': len(intervals),
            'nonzero_interval_count': len(nonzero),
            'first_gap': intervals[0][0], 'guaranteed_gap_lower_bound': min_gap,
            'same_pair_two_indices': [repeated[0][0], repeated[1][0]],
            'same_pair': list(pstar),
            'prefix_mismatch_hull_density': str(Fraction(
                sum(r-l+1 for l, r, p in intervals), intervals[-1][1])),
        })
    return {
        'period': period, 'coding': coding, 'beta': base,
        'phi': words, 'finite_closed_pair_count': len(gamma),
        'maximum_pair_length': max(len(p[0]) for p in gamma),
        'exact_concat_identities_checked': identity_count,
        'levels': levels,
    }


def cancellation_countercheck():
    period = '0123'
    words = compose_directive(period)
    digits = dict(zip(period, (-4, -4, 0, 13)))
    t = Qi(Fraction(1, 2), Fraction(-1, 2))
    def P(x):
        out = Qi()
        for c in reversed(x):
            out = out*t+digits[c]
        return out
    values = {}
    for b in '123':
        values[b] = P(words['0']+words[b])-P(words[b]+words['0'])
    assert not values['1'].nonzero()
    assert not values['2'].nonzero()
    assert values['3'] == Qi(Fraction(-1, 16), Fraction(-127, 2048))
    return {
        'purpose': 'Countercheck to the false claim that every expanded mismatch is nonzero.',
        'period': period, 'coding': digits, 'beta': '1+i', 'expansion_level': 1,
        'D_for_anchor_pairs': {b: q.json() for b, q in values.items()},
        'interpretation': 'Two anchored pairs vanish exactly; the third survives. This is not a counterexample to the target theorem.',
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    cases = [
        ('012', (0, 1, 2), '2'),
        ('0012', (-2, 0, 3), '1+i'),
        ('0123', (0, 1, 2, 3), '2'),
        ('012', (0, 0, 1), '1+i'),
        ('0123', (-4, -4, 0, 13), '1+i'),
    ]
    result = {
        'scope': 'Exact finite checks of formulas, actual shifts, and interval indexing only; no infinite-word theorem is inferred from these computations.',
        'arithmetic': 'Gaussian rationals using fractions.Fraction; no floating point.',
        'cases': [check_case(*case) for case in cases],
        'countercheck': cancellation_countercheck(),
        'status': 'PASS',
    }
    payload = json.dumps(result, ensure_ascii=False, indent=2)+'\n'
    if args.output:
        args.output.write_text(payload)
    print(payload)


if __name__ == '__main__':
    main()
