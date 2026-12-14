# A 24-labelled-rectangle counterexample to the homological Pisot conjecture

**Chunqing Liu and Chuyu Liu**

An explicit planar primitive FLC substitution with 24 marked rectangular
prototiles (four underlying shapes) and expansion
\(\Lambda=(9+4\sqrt5)I_2\) has
\(\dim_{\mathbb Q}\check H^1(\Omega;\mathbb Q)=4=d(\Lambda)\).
Its actual \(\mathbb R^2\)-translation action is not pure discrete in complex
\(L^2\) for the unique invariant probability. This folder concerns
[Conjecture 7.9](https://www.irif.fr/~berthe/Articles/AkiyamaBargeBertheLeeSiegel.pdf#page=34);
it is distinct from the four-prototile counterexample to Conjecture 7.6.

The one-dimensional input is the third power of \(A\mapsto BAA,\ B\mapsto BA\)
with lengths \((1+\sqrt5)/2,1\), marked by a regular \(S_3\) extension. The
planar space is identified with the diagonal \(S_3\) quotient of two copies
of that extension by a translation-equivariant homeomorphism. The finite
cohomology calculation is compared with the Čech cohomology of the
independently defined legal hull. A geometric cylinder indicator in that
same hull witnesses failure of density of the joint eigenspan.

## Lean entry points

- src/GeometricRuleProperties.lean and src/FiniteLocalComplexity.lean: the
  actual geometric rule, primitivity and finite local complexity.
- src/NativeRectangleCech.lean: comparison with the original Čech carrier.
- src/OriginalHullEndpoint.lean: the original translation and complex L² endpoint.
- src/OriginalEndpoints.lean: Pisot79.Native.original_space_cech_four_and_nonpure
  and Pisot79.Native.original_rule_and_space_certificate.

## Reproduction

The public package includes all 873 frozen sources in the project/vendor build
order, plus the locked build scripts. It can restore and hash-check them without
Git credentials, a network connection, Lean, or any private repository:

    python3 -B tools/reproduce.py --prepare-only --output /path/to/new-source-check

For a full reference rebuild, use the exact Lean 4.36.0 distribution on macOS
arm64. Supply a workspace with the pinned external packages in `.lake/packages`
and their matching cache objects. The eight external Git pins are identical to
those in the [7.6 Lake manifest](../../higher-dimensional-pisot-76/verification/lake-manifest.json).
A separate copy of that directory can be used to fetch the pinned mathlib
cache (`lake exe cache get`) and as the dependency root. The rebuild checks the
actual toolchain, sources, external Git revisions and compiled dependency
hashes rather than assuming that any cache is compatible.

    python3 -B tools/reproduce.py --dependency-root /path/to/dependency-workspace \
      --lean-home /path/to/lean-4.36.0 --output /path/to/new-empty-build

No PaperLib, TauCeti, or CRC checkout or existing build of those vendored
sources is needed. The necessary files are included with their recorded
hashes, licenses, and notices. The original Git references and compatibility
diffs are provenance only; neither fetching those commits nor applying the
diffs is part of the public reproduction procedure.

The reference receipt records 72 fresh project modules at trust 0, using
already source-verified frozen vendor closures, and only propext,
Classical.choice and Quot.sound for the final declarations. Source
preparation is not a second Lean kernel run. See
[verification-summary.json](verification-summary.json) for the exact scope.
