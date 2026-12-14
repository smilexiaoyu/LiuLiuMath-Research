# Higher-dimensional Pisot Conjecture 7.6: an aperiodic counterexample

**Chunqing Liu and Chuyu Liu**

## Result

A primitive planar substitution on four prototiles satisfies the hypotheses of
[Akiyama et al., Conjecture 7.6](https://www.irif.fr/~berthe/Articles/AkiyamaBargeBertheLeeSiegel.pdf#page=33).
Every tiling in its nonempty legal hull has trivial translation stabilizer.
The actual planar translation action fails to have pure discrete spectrum for
every invariant Borel probability on that hull; such a probability exists.

The two expanding eigenvalues come from different algebraic conjugacy
classes. This example does not address variants that require one conjugacy
class or the homological Conjecture 7.9.

## Lean and reproduction

- Main theorem: `Aperiodic76.Concrete.aperiodic_pisot76_counterexample`
  ([source](verification/Formal/AFullFinal.lean#L27)).
- [Exact statement](verification/Final-Theorem-Type.md) and
  [frozen build summary](verification/receipts/clean-build-summary.json).
- [Reproduction instructions](verification/README.md): Lean 4.36.0, 35 freshly
  checked project modules using the pinned dependency builds, with only the
  three standard Lean axioms for the endpoint. The Python witness checker
  checks finite combinatorial data, not the whole theorem.

## Citation

Cite the authors and the title above with the fixed source snapshot linked in
the public catalog. This is a Lean verification release, not a claim of
independent mathematical peer review.
