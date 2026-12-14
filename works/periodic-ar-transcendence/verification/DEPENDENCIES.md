# Fixed dependencies and reusable proofs

| Component | Revision |
|---|---|
| Lean | 4.36.0; compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| PaperLib | `6fbdced1be1cb1154052f19f5ca64052e32dc819` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| TauCeti | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| cslib | `22b39634cb3dc80d829683ad1f65c5680b722309` |
| cslib-frontier | `3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c` |
| Annual repository review base | `704d409a167f1834d9c4b31e8c03bba27373ed83` |

The full transitive package list is in `lake-manifest.json`. The verifier compares
each actual checkout HEAD to that manifest. It does not update dependency pins.

## Reuse

The previous 61 theorems are reused from the read-only `Periodic-AR-Verification`
baseline. All eight original files are retained unchanged; the local preservation
receipt checks their hashes and normalized equality with annual-package copies.

The actual theorem `NumberField.schmidt_subspace_theorem` is used twice through
`FixedBase.affine_relation`. Its exact quantified signature and transitive axiom
footprint were inspected before use. Mathlib/TauCeti provide the actual algebraic
number fields, place extensions, product formula, heights and linear algebra.
No algebraicity instance for all of ℂ over a number field is created.

The exact pinned declaration
`PaperLib.SymbolicDynamics.Substitution.pisotSubstitution_shift_and_suspension`
was inspected together with `TilingPurePoint`, `FlowEigenfunctions`, `Suspension`
and the real translation action. The formal main proof uses the same fixed
geometric/history carriers to prove the stronger overlap statement it needs.
It does not import `CoincidencePillar` or a `megatheorem` to obtain BPA termination.

Selected overlap, bounded-factor and termination proof bodies were adapted from
the local development source at commit
`7faea02fcf16f3606d55a368a55ecb6b64fcd8d5`. This is a **source provenance pin**,
not an additional Lake dependency or an assumption that a pending PR is accepted.
The local `BalancedPairs` modules contain actual proofs replayed against the
fixed `6fbdced…` interfaces. Source comparisons verify the carrier definitions.

The candidate theorem
`PaperLib.Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁` was inspected
in a separate scratch environment. It is not imported by this package: the
production proof contains the direct number-field gap argument.

## Cache provenance

Existing dependency caches were reused after comparing their source revisions.
The exact pinned PaperLib public-cache probe returned HTTP 403; it is not
recorded as a successful public cache hit. Missing reachable dependencies and
the changed fixed-baseline reverse cone were compiled once into a separate
local overlay. The original cache/source directories were not overwritten.

The final paper rebuild uses a fresh output directory with no previous paper
outputs on its search path. The closed main-proof export is then replayed in
Lean's kernel and an independent checker, so cached theorem acceptance alone
does not establish the final proof status. Exact local paths, commands, source
hashes and binary identities are in the separate verification receipts.
