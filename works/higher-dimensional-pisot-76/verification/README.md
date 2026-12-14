# A completely aperiodic counterexample to Pisot Conjecture 7.6

**Chunqing Liu and Chuyu Liu**

This development constructs four genuine planar prototiles with expansion
`diag(1 + sqrt(2), (1 + sqrt(5))/2)`. The substitution is primitive and has
finite local complexity. Its actual incidence characteristic polynomial is
`t^4 - 2*t^3 - 7*t^2 - 2*t + 1`, irreducible over the rationals. Its expansion
satisfies the Jordan–Pisot property in
[Akiyama et al., §7.1 and Conjecture 7.6](https://www.irif.fr/~berthe/Articles/AkiyamaBargeBertheLeeSiegel.pdf#page=33).

Every tiling in the nonempty full legal hull has trivial translation stabilizer.
The actual planar translation action nonetheless fails to have pure discrete
spectrum for every invariant Borel probability measure on that hull; such a
measure exists. The endpoint is
`Aperiodic76.Concrete.aperiodic_pisot76_counterexample` in
[Formal/AFullFinal.lean](Formal/AFullFinal.lean). The proof identifies a
permanent genuine overlap and proves non-density of the joint eigenfunctions
in complex L² directly through a separated translation orbit.

The two expanding eigenvalues are from different conjugacy classes. This is
not a counterexample to a variant requiring a single conjugacy class or to
the cohomological Conjecture 7.9. No literature-priority claim is made.

## Verify

Run the standard-library exact finite witness checker:

```sh
python3 -B Notes/check_witness.py
```

This checks the digits, matrix, initial overlap paths and parity invariant,
not the full geometric or spectral theorem. For the full verification,
prepare the nine pinned Lake dependencies including their compiled library
artifacts. With Lean 4.36.0:

```sh
python3 -B verify.py --lean /absolute/path/to/lean-4.36.0/bin/lean \
  --packages /absolute/path/to/.lake/packages --parallel 2 --label independent
```

The verifier uses a fresh project output directory and `--trust=0`. It does
not rebuild the dependency libraries from scratch. See the
[final statement](Final-Theorem-Type.md) and the
[clean-build summary](receipts/clean-build-summary.json) for the frozen
35-module run and its three standard axioms.
