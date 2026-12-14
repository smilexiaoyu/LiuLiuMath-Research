# Paper-to-Lean correspondence

**Manuscript:** *Transcendence of Periodic-Directive Arnoux–Rauzy Words over Algebraic Bases*
**Authors:** Chunqing Liu and Chuyu Liu
**Revision:** 15 December 2026. Numbers and pages refer to the revised 27-page PDF.

## Exact statement and source identity

```text
Papers.periodic_ar_algebraic_transcendence.periodic_ar_transcendence
  : Papers.periodic_ar_algebraic_transcendence.MainStatement
```

This is an audit of the unchanged frozen proof, not a new formalization. The source ZIP SHA-256 is `ca669145108595bd2825c435051ba98eb51dc31bcd0552190183780c16706f06`. All 45 Lean files and the three build/toolchain files in this release match that frozen source; see `Lean-source-SHA256SUMS`. The expanded statement was read in `Target.lean`; its proof body was read in `Main.lean`; the original raw acceptance logs were read separately.

| Printed Theorem 1.1 | Frozen source meaning |
|---|---|
| Arbitrary finite alphabet of size at least two | `A : Type*`, `[Fintype A]`, `[DecidableEq A]`, `2 ≤ Fintype.card A`; arbitrary universe. The equality instance is available for every finite alphabet and imposes no mathematical restriction. |
| Nonempty covering directive, first letter a | `a :: tail` and `∀ b, b ∈ a :: tail` |
| Rightmost substitution acts first | `morphism (a :: tail)`; the actual incidence convention is by columns |
| Actual prefix-limit word, existing uniquely | `IsLimitWord (a :: tail) a u`, discharged by `existsUnique_limitWord`; fixed point follows in `Limit.lean` |
| Nonconstant integer coding | `d : A → ℤ`, `Nonconstant d`; no injectivity or sign condition |
| Complex algebraic base of modulus greater than one | `β : ℂ`, `IsAlgebraic ℚ β`, `1 < ‖β‖`; no Pisot-base condition |
| Absolute convergence and transcendence | `Summable` of the norms and `Transcendental ℚ` of the `tsum`; exponent `-((j+1 : ℕ) : ℤ)` |

## Namespace and path conventions

Every **local public** declaration in the tables has prefix
`Papers.periodic_ar_algebraic_transcendence.`. Thus `Sparse.Aligned.block_eq` means `Papers.periodic_ar_algebraic_transcendence.Sparse.Aligned.block_eq`. Local source paths are relative to `Papers/periodic_ar_algebraic_transcendence/` in the frozen archive. Upstream declarations retain their written namespaces. Entries expressly labelled **source-private** are source-level helpers, not public names to pass to `#check`. Python illustrations are identified separately and are not Lean theorems.

A row may describe several sufficient Lean declarations realizing one expository statement. It does not assert that every displayed auxiliary statement exists as one separate declaration at its broadest possible level of generality. No main-theorem scope discrepancy was found.

## Numbered mathematical statements

| Printed statement / page | Lean declaration(s) | Proof or reusable dependency | Difference from the old manuscript route |
|---|---|---|---|
| Theorem 1.1, p. 1 (`thm:main`) | periodic_ar_transcendence : MainStatement | Main.lean; Target.lean; abs_summable, ar_sparseMismatchWitness, fixedBaseTranscendence | Same locked scope. The statement is unchanged; the sufficient proof path is now written out. |
| Lemma 1.2, p. 3 (`lem:prefix-limit`) | existsUnique_limitWord; IsLimitWord.fixed | Limit.lean; proper_extension, iterate_extends, iterate_prefix, iterate_length_gt | Expanded: the actual word exists uniquely, rather than leaving IsLimitWord as an unexplained hypothesis. |
| Lemma 1.3, p. 3 (`lem:absolute-convergence`) | abs_summable; series_summable | Target.lean; bounded finite digit range and a geometric majorant | Same result; the explicit bound is written in the text. Algebraicity is unnecessary for convergence. |
| Lemma 2.1, p. 3 (`sp:word-matrix`) | incidence_pos; incidence_product; incidence_det; arSubstitution_isPrimitive; arLimit_isFixedPoint | Words.lean; Incidence.lean; Spectral/BasicBridge.lean; Limit.lean | Expanded: actual covering images, rightmost-first product, column convention, fixed point, recurrence. |
| Lemma 2.2, p. 4 (`sp:strict-row`) | ARContraction.sum_norm_lt | Spectral/StrictPisotContraction.lean; minimum positive weight and bilinear pairing | New exposition of an actual proof, replacing reliance on a spectral citation alone. |
| Lemma 2.3, p. 4 (`sp:reverse-contraction`) | ARContraction.pairing_reverse; ARContraction.norm_eigenvalue_lt_one | Spectral/StrictPisotContraction.lean; source-private contraction induction | Expanded: reverse directive on weights and forward directive on complex coordinates; strict modulus <1. |
| Proposition 2.4, p. 5 (`sp:strict-pisot`) | incidence_isPisotMatrix; arSubstitution_isPisotMatrix | Spectral/StrictPisot.lean; Perron–Frobenius and the preceding contraction | Direct verified sufficient estimate. The text supplies the elementary row-sum bound; the exported result needs λ>1. |
| Lemma 2.5, p. 5 (`sp:irreducibility`) | irreducible_map_rat_of_simple_root_and_contracting_roots | Spectral/PisotIrreducible.lean; aeval_exceptional_eq_zero_of_monic_dvd; pinned TauCeti house lemmas | Expanded factor argument. Text uses the nonzero integral norm to express the conjugate obstruction; Lean uses house lemmas. |
| Corollary 2.6, p. 5 (`sp:irreducible-pisot`) | arSubstitution_isIrreduciblePisot; arSubstitution_incidence_det | Spectral/StrictPisot.lean and Spectral/BasicBridge.lean respectively; algebraic bridge irreducible_charpoly_of_isPisotMatrix in Spectral/PisotIrreducible.lean | Same intended conclusion, now with the determinant/irreducibility interface proved explicitly. |
| Lemma 2.7, p. 5 (`sp:aa-return`) | aa_at_return; arLimit_return_vector; arLimit_perron_return | Occurrence.lean; BalancedPairs/Specified.lean; positive left Perron vector | Expanded: k=length(φ(a))−1 and exact physical displacement ℓ_a. The text gives the two-sided compactness interpretation; no separate hull-return API is claimed. |
| Proposition 3.1, p. 6 (`sp:cycle-input`) | native_cycleNormComparison; exists_small_cycle_of_regular_packets; history_small_cycle (source-private helpers) | BalancedPairs/Overlap.lean and fixed NativeIndependent, NativeFiniteComparison, NativeFibres, ProjectedPacketEvent, NativeSmallCycle inputs | Actual geometry/history route replaces a citation-only pure-spectrum-to-BPA step. Deep imported statements and local chain extraction are separated. |
| Proposition 3.2, p. 8 (`sp:overlap`) | BalancedPairs.exists_common_descendant_of_overlap | BalancedPairs/Overlap.lean; pinned PaperLib.Pisot.Native.fast_cycle_of_disjoint_parents and PaperLib.Pisot.Native.exists_common_descendant_of_small_cycle | Actual positioned descendants, including equality of population coordinate and label; no symbolic-spectrum substitution. |
| Lemma 3.3, p. 8 (`sp:finite-offsets`) | BalancedPairs.finite_prefix_offsets | BalancedPairs/Overlap.lean; stable_population_majorant (source-private); PaperLib.Pisot.Native.summable_stable_row_mulVec in pinned PureDiscreteSpectrum/SpectralContraction.lean | Expanded: finite offsets for arbitrary seed words, retaining terminal prefix digits. |
| Proposition 3.4, p. 9 (`sp:bounded-pairs`) | BalancedPairs.exists_length_bound_and_coincidence_of_isIrreduciblePisot | BalancedPairs/Bound.lean; uniform_depth, inside_parent, parent-match and 2B arguments are source-private helpers | Replaces an abstract termination invocation with uniform actual cuts, factor bound, and singleton coincidence. |
| Theorem 3.5, p. 10 (`sp:prefix-termination`) | BalancedPairs.terminatesWithCoincidence_of_isIrreduciblePisot | BalancedPairs/Termination.lean; finite_returnPairs is source-private; actual canonical decompositions | This one-way theorem for any actual nonempty prefix is itself present in the frozen source. No universal iff is claimed. |
| Theorem 3.6, p. 10 (`sp:specified`) | arLimit_terminatesWithCoincidence; Sparse.lift_initial | BalancedPairs/Specified.lean; Sparse/Lengths.lean; pinned SymbolicDynamics.Substitution.balancedLift_coincidence | Prefix remains exactly [a]. Finite closure, all actual returns, initial coincidence, and absorption are stated explicitly. |
| Lemma 4.1, p. 11 (`co:multiplier`) | Z_append_sub; Z_rightCompose_sub; nonconstant_rightCompose | Invariant.lean; Seed.lean; denominator_ne_zero and multiplier_ne_zero | Existing invariant retained, with the exact right-composition factor derived. |
| Corollary 4.2, p. 11 (`co:seed-nonzero`) | nonconstant_iterate; seed_ne_zero; P_commutator | Seed.lean; Invariant.lean; Nonconstant d | Existing finite-word result reused; it is not treated as an interval-nonvanishing theorem. |
| Remark 4.3, p. 11 (`co:cancellation`) | cancellation_countercheck (exact Python illustration) | checks/if2_exact_checks.py in the frozen archive | Illustration only, not a Lean theorem or a premise. Demonstrates that individual seed evaluations may vanish. |
| Lemma 4.4, p. 12 (`co:actual-seeds`) | Sparse.seed_irreducible; Sparse.seed_return; Sparse.closed_seeds | BalancedPairs/Specified.lean; literal aa and aba consecutive returns | Expanded: formal seeds are connected to real returns before use of finite closure. |
| Lemma 4.5, p. 12 (`co:rows-recurrence`) | Sparse.pack_fst; Sparse.Packed.rows; Sparse.Packed.recurs | Sparse/Stream.lean; actual stream built from F_N(u) | Replaces any unsupported primitivity of the lift with recurrence of the descendants that actually appear. |
| Lemma 4.6, p. 13 (`co:absorption`) | Sparse.exists_loss_step; Sparse.absorption | Sparse/Lengths.lean; initial coincidence, actual future lengths, uniform length ratio | Future symbolic lengths replace the old Perron-mass asymptotic presentation. |
| Lemma 4.7, p. 14 (`co:prefix-density`) | Sparse.choose_depth; enclose_prefix (source-private) | Sparse/Density.lean; pack_extent and the complete-prefix enclosure | Expanded: factor 1+C, a reserved factor two, and a threshold independent of future depth. |
| Lemma 4.8, p. 14 (`co:survivors`) | Sparse.nonzero_factor; Sparse.Packed.enumerate | Sparse/Survivors.lean; finite actual type set and one common frequent set | Expanded: one actual type supplies two occurrences on the same infinite set; no intersection of unrelated infinite sets. |
| Lemma 4.9, p. 15 (`co:endpoints`) | Sparse.mismatch_ends; Sparse.Aligned.last_ne; Sparse.Aligned.common; Sparse.Aligned.first_bounds | Sparse/Alignment.lean; irreducibility and preserved final letters | Actual symbolic endpoints; they are not asserted to have nonzero coded digit differences. |
| Proposition 4.10, p. 15 (`co:interval-bounds`) | Sparse.Aligned.cover_block; Sparse.Aligned.prefix_density; Sparse.Aligned.lower_gaps; Sparse.endpoint_bound; Sparse.displacement_tendsto | Sparse/Alignment.lean and Sparse/Estimates.lean; exhaustive mismatch enumeration | Closed natural intervals. Uniform lower gaps and fixed-index upper endpoints replace any stronger index-uniform upper-gap assertion. |
| Lemma 4.11, p. 16 (`co:block-identity`) | Sparse.Aligned.block_eq; Sparse.Aligned.block_ne | Sparse/Blocks.lean; source-private block_full and trim_block | Exact sign and exponent: D=−t^(H+1)Q. Restoring deleted equal-symbol positions contributes zero. |
| Proposition 4.12, p. 17 (`co:sparse-witness`) | ar_sparseMismatchWitness | Sparse/Witness.lean; every field of SparseMismatchWitness constructed | Same main scope, fully connected actual intervals. β is fixed first; its algebraicity is unnecessary here. |
| Theorem 5.1, p. 17 (`nt:criterion`) | fixedBaseTranscendence; FixedBaseTranscendenceStatement | NumberTheory/FixedBase.lean and FixedBaseTarget.lean; norm_summable_div_pow_of_bounded | Standalone fixed-base formulation with the actual sufficient witness; no uniform strong-echo premise. |
| Lemma 5.2, p. 18 (`nt:tails`) | shifted_series_identity; SparseMismatchWitness.remainder_eq_tail; SparseMismatchWitness.norm_remainder_le; SparseMismatchWitness.core_error_tendsto_zero | NumberTheory/TailIdentity.lean, IntervalCover.lean, TailError.lean, TailLimits.lean | Normalized exponent −(i+1), inclusive right endpoint, and first remaining denominator exponent T+2. |
| Lemma 5.3, p. 19 (`nt:uniform`) | FixedBase.control_exists; FixedBase.Control.initial_height; FixedBase.Control.block_height; FixedBase.Control.block_mass; FixedBase.Control.survivor | NumberTheory/Digits.lean, Places.lean, HeightEstimates.lean | Relative heights and one fixed rate Λ. S-unit scaling charges the block length, not its starting position. |
| Theorem 5.4, p. 20 (`nt:subspace`) | NumberField.schmidt_subspace_theorem (upstream) | Pinned PaperLib SchmidtSubspace.lean; pinned TauCeti ApproxProd.lean | Exact imported algebraic-extension form stated, with vectors and resulting subspaces over K. Not the rational or real-only specialization. |
| Corollary 5.5, p. 21 (`nt:one-form`) | FixedBase.affine_relation; exists_ne_zero_relation_frequently_of_finite_cover | NumberTheory/AffineSubspace.lean, LocalProducts.lean, FiniteCover.lean | Independent forms, compatible places, nonzero vectors, proper K-subspaces, and infinite-subset extraction are verified explicitly. |
| Lemma 5.6, p. 21 (`nt:gap-zero`) | FixedBase.gap_zero | NumberTheory/Gap.lean; relative scalar height and product formula | Direct scalar arithmetic argument. No broader Laurent-polynomial gap theorem is imported. |
| Lemma 5.7, p. 21 (`nt:split`) | FixedBase.split_relation; FixedBase.growing_gap | NumberTheory/Gap.lean; fixed last coefficient, cuts, enlarged finite-place set, local O(s_n) bounds | Direct sufficient relation-splitting proof replaces the old more general lacunary-polynomial formulation. |
| Lemma 5.8, p. 23 (`nt:selection`) | FixedBase.select; FixedBase.Selection.active; FixedBase.Selection.bounds | NumberTheory/Selection.lean; source-private large_prefix and freeze | Order is β/control → density → two survivors/common set → m → exact support J. No base-uniform extraction. |
| Remark 5.9, p. 25 (`nt:normalization`) | mul_mismatchBlock; mismatchBlock_ne_zero_iff_unshifted; fixedBase_unshifted | NumberTheory/FixedBase.lean; multiplication by the nonzero algebraic base | Exact public normalization declarations, with a scope remark about the absence of any uniform strong-echo conclusion. |

## Equations that implement the two arithmetic applications

| Printed equation / page | Lean declaration(s) | Dependency | Role / difference |
|---|---|---|---|
| (5.6), p. 19 (`nt:height`) | NumberField.mulHeight_eq; NumberField.mulHeight₁_eq; FixedBase.volume; FixedBase.weight | Pinned Mathlib height API and NumberTheory/Places.lean | Relative height: real multiplicity 1, complex multiplicity 2; no division by the degree. |
| (5.7), p. 19 (`nt:cofactor`) | FixedBase.mass; FixedBase.rest; FixedBase.cofactor; FixedBase.cofactor_mul | NumberTheory/Places.lean; LocalProducts.lean | Omitted-coordinate product is defined even if the prefix coordinate is zero. |
| (5.21), p. 24 (`nt:first-cofactor`) | FixedBase.Selection.point_cofactor; FixedBase.Selection.blocks_mass | NumberTheory/ProductBounds.lean | Fixed Λ and length-based block product bounds; no dimension-dependent density circularity. |
| (5.22), p. 24 (`nt:vector-heights`) | FixedBase.Selection.point_height; FixedBase.Selection.blocks_height | NumberTheory/ProductBounds.lean | One relative-height bound for both vectors, independent of the number of retained blocks. |
| (5.23), p. 24 (`nt:first-approximation`) | FixedBase.Selection.first_estimate; FixedBase.product_bound; FixedBase.exponential_bound | NumberTheory/SmallForms.lean; ProductBounds.lean; LocalProducts.lean | The negative height exponent has the correct inequality direction. |
| (5.24), p. 24 (`nt:first-relation`) | FixedBase.affine_relation; FixedBase.firstForm; FixedBase.first_pivot; FixedBase.extend_relation | NumberTheory/AffineSubspace.lean; Core.lean; FixedBase.lean | First actual Subspace-Theorem use gives a fixed K-coefficient relation on an infinite subset. |
| (5.25), p. 24 (`nt:core-removed`) | FixedBase.Selection.remove_prefix; FixedBase.core_limit; FixedBase.eliminate | NumberTheory/Relations.lean; Core.lean | Gap splitting kills block coefficients; the exact prefix identity and limits imply zero core and α∈K. |
| (5.26), p. 24 (`nt:second-cofactor`) | FixedBase.Selection.blocks_cofactor; FixedBase.Selection.second_estimate; FixedBase.Selection.exclude_relation; FixedBase.totalForm; FixedBase.total_pivot | NumberTheory/ProductBounds.lean; SmallForms.lean; Relations.lean; Core.lean | Second Subspace-Theorem use retains the same nonzero support; the marked block lower bound permits division; gap splitting then contradicts a nonzero relation. |

The proof of Theorem 5.1 is assembled in the source-private `FixedBase.contradiction_of_algebraic`, and exported by `fixedBaseTranscendence`. The main proof in Section 6 uses `ar_sparseMismatchWitness` and `fixedBaseTranscendence` with the same sign and exponent conventions. Its right endpoint is called `r` in Section 4 and `h` in Section 5; the completion proof explicitly identifies them.

## Pinned external statements

- **PaperLib:** `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
- **Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **TauCeti:** `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.

The exact real-flow entry point is `PaperLib.SymbolicDynamics.Substitution.pisotSubstitution_shift_and_suspension` in [the fixed source](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum.lean). Its `TilingPurePoint` conclusion concerns complex L² and simultaneous eigenfunctions for every real translation, with every positive left Perron roof. Sections 2–3 establish the irreducible Pisot and roof hypotheses. The local balanced-pair proof uses the finer native geometry below, rather than that public theorem followed by a general Sirvent–Solomyak equivalence. No `CoincidencePillar` placeholder is used.

The exact arithmetic entry point is `NumberField.schmidt_subspace_theorem` in [fixed SchmidtSubspace.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/DiophantineApproximation/SchmidtSubspace.lean). It permits coefficients in an algebraic extension F/K and returns proper K-linear subspaces covering K-vectors. Its public proof uses `NumberField.SchmidtReduction.schmidt_subspace_of_parametric` and `NumberField.SchmidtDescent.parametric_subspace_theorem`. The local arithmetic section fixes K=ℚ(β), and under the contradiction hypothesis forms the finite extension F=K(α); it does not assume ℂ/K algebraic. Ground-field place multiplicities and the relative-height normalization are retained.

### Native geometric input behind Proposition 3.1


All files in this section are in pinned `PureDiscreteSpectrum/`. These are proved source declarations, not PR-status assertions.

#### (a) Comparison of actual finite chains

`NativeIndependent.lean`, declaration `native_initial_iterates_fraction_independent`, proves that the first q−1 ordinary edge-substitution iterates of any nonzero closed chain are independent over `FractionRing Laurent`. `NativeFiniteComparison.lean` provides `native_closed_mem_fraction_iterate_span`, `native_cycle_comparison_from_finite_span`, and `native_cycle_comparison_from_finite_independence`. The last two conclude a positive constant, uniform in forward iteration level, comparing the **actual** `chainL1` masses. Their proof uses actual `edgeSubstitution`, its semilinearity, finite denominator clearing, and `native_pisot_iterate_band_division`. The local private `native_cycleNormComparison` inserts q−1 and obtains the exact quantifiers of part (a): arbitrary nonzero closed C and arbitrary closed D. No coincidence or mass assumption is an input.

#### (b1) Actual phase, history, and positive packet rank

`NativeTorusPhase.lean`, `exists_native_torus_lift`, constructs phase data from primitive irreducible Pisot and Perron-roof hypotheses. `NativeTorusLift.phase` is a phase of the actual suspension. The local `history_small_cycle` uses the literal level-zero projection `fun x => x.val 0`, with `NativeHistory.continuous_level 0`; no later replacement projection theorem is imported.

The history real flow translates level j by s/lambda^j, so its level-zero observation is the actual real translation by s. `NativeHistory.inflation` is bijective, the phase group's affine inflation is injective, and the actual factor intertwines them.

`NativeFibres.lean`, `exists_dense_disjoint_history_fibres`, supplies positive rank c, Haar-almost-everywhere fibre cardinality c, and dense regular fibres whose distinct projected rows are tile-disjoint. **Only c>0 is required, not c>1.**

#### (b2) Discrepant packets, including c=1

`ObservationProjectedPackets.lean`, `exists_projected_complete_packets_unequal_tile_multiplicity`, takes `hc : 0 < c`. It produces two complete packets over the same phase whose **actual labelled tile endpoint multiplicities** differ, at an endpoint within any prescribed positive neighbourhood of zero. Hence its result remains available for c=1. The local proof takes neighbourhood radius one; no rank-greater-than-one premise enters the slow-cycle construction.

`ProjectedPacketRegular.lean`, `projected_regular_row_separation` and `invariant_ae_permuted_projected_rows`, proves that the two projected packet observations agree up to permutation almost everywhere for **every** invariant probability measure on the same-phase packet-pair space.

`ProjectedPacketEvent.lean`, `exists_closed_null_native_packet_event`, returns a **closed** set B that is null for every invariant probability measure and detects a multiplicity discrepancy of a labelled tile whose start is in `Icc (-(ℓ i)) 0`. Its supporting `finite_native_tile_offsets` controls actual near offsets. B detects a covering-tile discrepancy, not just a symbolic inequality at one endpoint.

The local construction uses `projectedPacketImageIterate` and `projectedPacketImageIterate_rows`. Therefore the two observations at stage n are literally the genuine n-fold inflations of the chosen pair. The source does not posit an unrelated sequence with a desired decay property.

#### (b3) Cut-and-inflate identity and a fixed nonzero slow cycle

`NeutralCuts.lean`, `exists_two_neutral_cuts`, obtains cuts on either side of the observed discrepancy, avoiding an arbitrary countable exceptional set and with the translated point outside B. At those cuts the crossing-tile multiplicities agree.

`NativeObservedCycle.lean`, `grid_of_packet_disagreement`, places the discrepancy on the common population grid. Its `exists_small_cycle_of_observed_packet_pair` constructs a finite closed chain. The statement explicitly requires real-flow-equivariant observations and observations of the genuine inflation sequence; the local proof supplies both.

`NativeResidualCover.lean` contains the exact identity `native_cut_disagreement`: inequality of cut descendant occurrence counts is equivalent to being **inside the inflated cuts** and having inequality of the corresponding full inflated-row profiles. It is derived from `inflated_cut_count_difference` in `NativeCutResidual.lean`. Thus cancellation is tracked with actual positioned occurrence counts. In the same module `native_residual_event_cover` covers every residual tile interval by the actual orbit-window event, with one fixed multiple of the inflated window length.

`NativePacketMass.lean`, `ae_tileMass_inflate_packetCutCycle_domination`, controls signed coefficient mass by the number of cut segments over the orbit-window event. Endpoint issues are handled almost everywhere, and cancellation reduces the bound.

`NativeSmallCycle.lean`, `native_cut_cycle_small_growth`, takes equal multisets of cut starts and ends, one literal nonzero coefficient, and the residual-cover statement. It concludes that the **fixed** `packetCutCycle P Q` is nonzero and closed and that its normalized mass tends to zero. This is not a family of cycles selected anew at each level.

The local private `exists_small_cycle_of_regular_packets` and `history_small_cycle` assemble every premise from the pinned primitive Pisot data. The manuscript states the two quantitative estimates and exposes this extraction. Its deep external inputs are the listed phase, packet, finite-independence, and strip theorems; it does not claim to reprove the entire Liu–Liu development within this paper.


Local `Overlap.lean`, `Bound.lean`, and `Termination.lean` record proof-source adaptations from revision `7faea02fcf16f3606d55a368a55ecb6b64fcd8d5`. Their proof bodies are present in the frozen archive. That provenance is not an extra imported dependency or evidence based on pending-PR status; imported public modules remain at the fixed PaperLib revision above.

## Deliberately retained exposition/code distinctions

1. The word-existence and absolute-convergence assertions are written in the main theorem for readability; Lean combines `MainStatement`, `existsUnique_limitWord`, and the proved analytic lemmas. No existence hypothesis remains unproved.
2. The paper expresses the characteristic-polynomial obstruction using the integral norm; the source uses the corresponding algebraic-house lemmas. The paper spells out the cyclic-span proof of Perron-height independence and the two-sided compactness interpretation of the actual one-letter return. These are sufficient mathematical explanations, not claims of new standalone Lean APIs.
3. The manuscript uses the actual finite closed family and future symbolic-length loss. It makes no primitivity assumption on the balanced-pair lift. An upper gap bound may depend on a fixed interval index; only the lower bound is uniform over all indices.
4. A surviving seed is not equated with a nonzero interval. Actual occurrence, decomposition, a common infinite set, and the exact factor `−t^(H+1)` are all necessary steps. Remark 4.3's finite countercalculation illustrates cancellation and is not an infinite-word proof.
5. The old broad Laurent-polynomial gap statement is replaced by the source's sufficient fixed-field relation-splitting argument. β is fixed before the density and witnesses; two surviving indices, a sufficiently long prefix, and its exact support are selected in that order. No assertion of base-uniform strong echoing is made.
6. The frozen `formalization.yaml` still records the old TeX SHA-256 `61da2706812c7152a415f9ebbe524b1d94bccc3cf5a7974158daf3456c7da0f4`. The revised manuscript has a separate identity in `Periodic-AR-Manuscript-Verification.json`. Frozen source and metadata were not modified.

## Mechanical acceptance versus this revision

The original v5 raw records report 99 passing checks, including direct fresh Lean module compilation, source-options, runLinter, module-system, transitive axiom audit, proof export, Lean kernel replay, and independent Nanoda replay. The theorem's transitive axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`. Those are original recorded proof checks; none was rerun for this manuscript revision. All 60 frozen file hashes were rechecked here.

This revision performed source/text correspondence, primary-literature checking, bibliography and cross-reference checks, PDF compilation and page inspection. No native `lake build`, remote CI, new remote CLA check or maintainer review is represented as passed. The original public-source intake is **FAIL**, not a successful publication gate. Mechanical replay is not human peer review.
