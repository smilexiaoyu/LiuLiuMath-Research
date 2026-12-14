# Manuscript-to-Lean correspondence

Source: the 15-page manuscript identified in `formalization.yaml`. Numbering is
read from its compiled cross-reference data. All names below have prefix
`Papers.periodic_ar_algebraic_transcendence.` unless explicitly qualified.

| Manuscript item | Lean declaration(s) | Fidelity and scope |
|---|---|---|
| Theorem 1.1 | `MainStatement`; `periodic_ar_transcendence` | Exact main statement, with absolute convergence and an arbitrary-universe finite alphabet. |
| §1 limit definition | `L`; `morphism`; `IsLimitWord`; `existsUnique_limitWord` | Actual rightmost-first substitution and unique infinite prefix limit. |
| Lemma 2.1 | `incidence_isPisotMatrix`; `arSubstitution_isIrreduciblePisot` | General AR strict contraction and rational irreducibility are proved directly. |
| Matrix convention, equation (1) | `incidenceMatrix_int_arSubstitution`; `incidence_product`; `incidence_det` | Column-count convention is related by transpose to the public row convention. |
| Lemma 2.2 | `aa_at_return`; `aa_infSlice_at_return` | Actual adjacent occurrence at `|φ(a)|−1`, not a presumed initial `aa`. |
| §2 real return | `arLimit_return_vector`; `arLimit_perron_return` | Exact real prefix-coordinate difference for a positive Perron roof. |
| §2 specified prefix termination | `arLimit_terminatesWithCoincidence` | Exact `[a]` conclusion; proved through local positioned overlaps and bounded factors, not a verbatim formalization of both Sirvent–Solomyak statements. |
| §3 actual seed coverage | `Sparse.seed_return`; `Sparse.closed_seeds` | Actual consecutive returns enter one finite closed family. |
| Equation (3), actual projections | `Sparse.Packed.rows`; `Sparse.Packed.aligned` | Both projections are the actual word and its specified shift. |
| Lemma 3.1, recurrence used in the proof | `Sparse.Packed.recurs` | The needed actual-type recurrence is proved directly; no claim to the more general standalone formulation. |
| Lemma 3.2 and equation (4) | `Sparse.absorption`; `Sparse.choose_depth`; `Sparse.Aligned.prefix_density` | Future descendant word-length weights prove the required uniform prefix estimate. |
| Lemma 4.1 and equation (5) | `Z_append_sub`; `Z_rightCompose_sub`; `multiplier_ne_zero` | Exact nonzero-factor identity, reused from the baseline. |
| Equation (6) | `P_commutator` | Exact finite-word commutator identity. |
| Corollary 4.2 | `nonconstant_directive`; `nonconstant_iterate`; `seed_ne_zero` | No assumption that every individual seed evaluates nonzero. |
| Lemma 5.1 | `Sparse.mismatch_ends`; `Sparse.Aligned.last_ne` | Expanded noncoincidences end in a real symbolic mismatch. |
| Proposition 5.2, covering and order | `Sparse.block_exists`; `Sparse.Aligned.cover_block`; `Sparse.Aligned.gaps` | All actual encoded disagreements are covered by ordered nonempty closed intervals. |
| Proposition 5.2, scale estimates | `Sparse.displacement_tendsto`; `Sparse.Aligned.lower_gaps`; `Sparse.endpoint_bound` | Initial and later lower gaps and the fixed-index upper endpoint bound required in Theorem 6.1. The proof does not require a uniform upper gap over all indices. |
| Proposition 5.2, two survivors | `Sparse.Packed.enumerate`; `Sparse.Aligned.block_ne`; `ar_sparseMismatchWitness` | Two actual intervals remain nonzero on one common frequent set, after fixing the base. |
| Equation (10), normalization | `Sparse.Aligned.block_eq`; `mul_mismatchBlock`; `mismatchBlock_ne_zero_iff_unshifted` | The normalized interval evaluation is exactly `-t^(H+1) Q`; multiplying by β gives the manuscript's convention. |
| Theorem 6.1 | `FixedBaseTranscendenceStatement`; `fixedBaseTranscendence`; `fixedBase_unshifted` | Fixed-base theorem proved in both conventions. |
| Lemma 6.2, gap input actually used | `FixedBase.gap_zero`; `FixedBase.split_relation` | A direct number-field relation gap lemma replaces the more general Laurent-polynomial statement; it is not assumed as an external result. |
| Equations (11)–(13), local heights | `FixedBase.Control`; `FixedBase.control_exists`; declarations in `Places`, `Digits`, `HeightEstimates` | Actual finite places, S-units and relative heights at the pinned library normalization. |
| Equation (14), subspace theorem | `FixedBase.affine_relation`; `NumberField.schmidt_subspace_theorem` | The latter is the pinned proved theorem; the former constructs the compatible places and obtains a relation over the ground field. |
| Equations (15)–(16), order of choices | `FixedBase.select` | Base and height control, density, two survivors, large finite prefix, then exact nonzero support. |
| Equations (17)–(18), tail | `shifted_series_identity`; `SparseMismatchWitness.remainder_eq_tail`; `SparseMismatchWitness.norm_remainder_le` | Closed right endpoint T gives a tail starting at T+1, with first normalized exponent −(T+2). |
| Equations (19)–(21), products and heights | declarations in `LocalProducts`, `ProductBounds`, `SmallForms` | Both subspace approximation bounds, independence and height powers are proved. |
| Equations (22)–(23), prefix elimination | `FixedBase.Selection.remove_prefix`; `SparseMismatchWitness.core_error_tendsto_zero` | First relation removes all blocks; normalized and unnormalized limits give an exactly zero core. |
| §6 second application | `FixedBase.Selection.exclude_relation`; `fixedBaseTranscendence` | The second nonzero relation is contradicted by the same gap proof. |
| §7 assembly | `periodic_ar_transcendence` | Constructs every sparse witness and applies the fixed-base theorem without an additional hypothesis. |
| §8 nondegeneracy | `main_hypotheses_joint_witness` | A joint infinite-word witness with merged coding and nonreal algebraic base; finite regressions are separate. |

## Module groups

The eight baseline modules are `Words`, `Invariant`, `Seed`, `Limit`, `Occurrence`,
`Survival`, `Incidence` and `Target`. The old namespace is retained only in the
read-only original; annual-package copies use the required namespace.

`Spectral` provides the actual matrix and carrier bridges. `BalancedPairs`
contains the locally checked overlap and termination proofs. `Sparse` constructs
the actual interval witness. `NumberTheory` proves the reusable fixed-base
criterion. `Main` closes the original target. `JointWitness` records nondegeneracy.
`Spectral.Targets` keeps the earlier three interface signatures together with
proved wrappers; they are no longer open proof obligations.

The exact main theorem does not assert the uniform-witness strong-echo property,
does not extend to arbitrary nonperiodic directives, and does not assert that
each individual mismatch has nonzero evaluation.
