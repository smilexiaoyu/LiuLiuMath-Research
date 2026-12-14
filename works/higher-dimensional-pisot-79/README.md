# Higher-dimensional homological Pisot Conjecture 7.9: a planar counterexample

**Chunqing Liu and Chuyu Liu**

## Result

For [Akiyama et al., Conjecture 7.9](https://www.irif.fr/~berthe/Articles/AkiyamaBargeBertheLeeSiegel.pdf#page=34),
the example is a primitive planar substitution on 24 marked rectangles
(four underlying shapes) with inflation `Λ = (9 + 4√5) I₂`.
The original legal hull has rational first Čech cohomology of dimension
`4 = d(Λ)`. Its actual planar translation action is not pure discrete in
complex L² under the unique invariant probability.

This is a distinct example from the four-prototile counterexample to
Conjecture 7.6.

## Lean and reproduction

- Main theorem: `Pisot79.Native.original_rule_and_space_certificate`
  ([source](verification/src/OriginalEndpoints.lean#L34)).
- [Reproduction instructions](verification/README.md) and
  [frozen verification summary](verification/verification-summary.json).
  The recorded Lean 4.36.0 run on macOS arm64 freshly checked 72 project
  modules using already source-verified frozen dependencies. The main theorem
  uses only the three standard Lean axioms.
- The source lock describes the exact inputs, not a claim of a separately
  reproduced all-source build on other platforms. The package requires
  the pinned external Lake packages and the reference Lean/cache artifacts.
  All 873 project/vendor sources can be prepared offline from this snapshot.

## Citation

Cite the authors and the title above with the fixed source snapshot linked in
the public catalog. This is a Lean verification release, not a claim of
independent mathematical peer review.
