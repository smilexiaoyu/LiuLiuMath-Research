#!/usr/bin/env python3
"""Independent exact check of the four-tile aperiodic witness.

Python standard library only; no floating point and no generated geometry.
This checks the finite input and the closed two-state parity invariant.
It does NOT certify compactness, the full legal hull, or the L2 implication:
those are proved in the accompanying mathematical document.
"""
from itertools import permutations
from pathlib import Path
import json


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def scale(n, x):
    return (n * x[0], n * x[1])


def times_root(x, b):
    # rho^2 = b*rho + 1
    return (x[1], x[0] + b * x[1])


H = {
    "A": (("A", (0, 0)), ("A", (0, 2)), ("B", (0, 4))),
    "B": (("A", (0, 0)),),
}
V = {
    "C": (("C", (0, 0), (0, 0)), ("D", (0, 1), (0, 0))),
    "D": (("C", (0, 0), (1, 0)),),
}
LABELS = ("AC", "AD", "BC", "BD")


def path(horizontal, vertical):
    assert len(horizontal) == len(vertical)
    i, j, x, y = "A", "C", (0, 0), (0, 0)
    for h, v in zip(horizontal, vertical):
        i, dx = H[i][int(h)]
        j, dy, shear = V[j][int(v)]
        x = add(times_root(x, 2), add(dx, shear))
        y = add(times_root(y, 1), dy)
    return i + j, x, y


def poly_add(p, q):
    return [
        (p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
        for i in range(max(len(p), len(q)))
    ]


def poly_mul(p, q):
    ans = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            ans[i + j] += x * y
    return ans


def characteristic(matrix):
    n = len(matrix)
    result = [0] * (n + 1)
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = [(-1) ** inversions]
        for i, j in enumerate(perm):
            term = poly_mul(term, [-matrix[i][j], 1] if i == j else [-matrix[i][j]])
        result = poly_add(result, term)
    return result


def run():
    # Read no generator output: reconstruct the actual child counts from H,V.
    matrix = [[0] * 4 for _ in range(4)]
    for col, (i, j) in enumerate(LABELS):
        for ii, _ in H[i]:
            for jj, _, _ in V[j]:
                matrix[LABELS.index(ii + jj)][col] += 1
    expected = [[2, 2, 1, 1], [2, 0, 1, 0], [1, 1, 0, 0], [1, 0, 0, 0]]
    assert matrix == expected
    square = [[sum(matrix[i][k] * matrix[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    assert all(x > 0 for row in square for x in row)
    charpoly = characteristic(matrix)
    assert charpoly == [1, -2, -7, -2, 1]
    assert sum(charpoly) == -9
    assert sum(c * (-1) ** i for i, c in enumerate(charpoly)) == -1
    # In the only quadratic-factor case left by Gauss: (a+1)^2=10.
    # 3^2 < 10 < 4^2 excludes every integer square, without a search bound.
    assert 3**2 < 10 < 4**2
    witnesses = {
        "seed": ("011", "010", ("AC", (3, 6), (1, 1))),
        "a": ("00000", "00010", ("AC", (1, 0), (1, 1))),
        "b": ("00000", "00100", ("AC", (0, 1), (1, 2))),
        "c": ("00001", "01010", ("AC", (2, 4), (3, 4))),
        "d": ("00000", "10000", ("AC", (2, 5), (3, 5))),
    }
    actual = {}
    for name, (hp, vp, target) in witnesses.items():
        actual[name] = path(hp, vp)
        assert actual[name] == target
    u = (sub(actual["b"][1], actual["a"][1]), sub(actual["b"][2], actual["a"][2]))
    assert u == ((-1, 1), (0, 1))
    returned_difference = (
        sub(sub(actual["d"][1], u[0]), actual["c"][1]),
        sub(sub(actual["d"][2], u[1]), actual["c"][2]),
    )
    assert returned_difference == ((1, 0), (0, 0))
    # A finite inductive invariant, not a finite-depth experiment:
    # multiplication by alpha modulo 2 swaps these two NONZERO states.
    invariant = {(1, 0), (0, 1)}
    parity_step = lambda z: tuple(t % 2 for t in times_root(z, 2))
    assert (1, 0) in invariant and (0, 0) not in invariant
    assert {parity_step(z) for z in invariant} == invariant
    # alpha * (alpha - 2) = 1 in Z[alpha].
    assert times_root((-2, 1), 2) == (1, 0)
    return {
        "status": "PASS",
        "scope": "exact finite rule, seed and overlap witnesses; closed all-depth parity invariant",
        "not_certified_by_this_program": ["tile topology", "full hull existence and FLC", "Meyer property", "aperiodicity", "actual complex L2 spectrum"],
        "matrix": matrix,
        "matrix_squared": square,
        "charpoly_low_to_high": charpoly,
        "witnesses": actual,
        "same_type_return": u,
        "returned_difference": returned_difference,
        "parity_invariant": sorted(invariant),
    }


if __name__ == "__main__":
    receipt = run()
    print(json.dumps(receipt, indent=2, ensure_ascii=False))
