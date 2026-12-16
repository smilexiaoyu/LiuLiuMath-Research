# Periodic-directive Arnoux–Rauzy transcendence

> This formalization is of the private 15-page manuscript *Transcendence of
> Periodic-Directive Arnoux–Rauzy Words over Algebraic Bases* by Chunqing Liu and
> Chuyu Liu, identified by its exact source hash in
> [`formalization.yaml`](formalization.yaml). Statements about the source refer
> to that version. It has no verified public arXiv identifier, DOI, or canonical
> public URL. **Public-source preflight has not passed.**

The main result is proved by
`Papers.periodic_ar_algebraic_transcendence.periodic_ar_transcendence` in
[`Main.lean`](Papers/periodic_ar_algebraic_transcendence/Main.lean).
Its type is the original `MainStatement.{u}` at an arbitrary universe. The
verification receipt and the scope of the public replay are described in
[VERIFICATION.md](VERIFICATION.md). The [paper-to-Lean map](../Paper-to-Lean.md)
identifies the corresponding statements and files.

## The result

Let `A` be any finite alphabet with at least two letters. Let `a :: tail`
contain every letter, let `L a a = [a]` and `L a b = [a,b]` for `b ≠ a`, and
compose the substitutions with the rightmost one acting first. If `u` is the
prefix limit of the iterates starting at `a`, then for every nonconstant
integer-valued coding `d` and every complex algebraic `β` with `1 < ‖β‖`,

\[
\sum_{j\geq 0} d(u_j)\,\beta^{-j-1}
\]

converges absolutely and is transcendental over the rationals. The result allows
merged letters, negative digits, and nonreal bases. There is no Pisot assumption
on the evaluation base and no requirement that it equal a substitution root.

```lean
import Papers.periodic_ar_algebraic_transcendence.Main

#check Papers.periodic_ar_algebraic_transcendence.periodic_ar_transcendence
#print Papers.periodic_ar_algebraic_transcendence.MainStatement
```

The prefix limit is not a hidden existence assumption:
`existsUnique_limitWord` proves its existence and uniqueness under precisely the
coverage and cardinality hypotheses. `main_hypotheses_joint_witness` additionally
combines the period `012`, a genuinely nonconstant infinite coded word with
coding `(0,0,1)`, and the nonreal algebraic base `1+i` in one proved instance.

## Proof organization

Two mechanisms are needed. Finite balanced-pair termination and absorption into
coincidences make discrepancies sparse. The normalized finite-word evaluation
prevents all discrepant blocks from cancelling at a fixed base. The first
mechanism alone would not suffice: individual nontrivial discrepancy blocks can
have zero evaluation at an algebraic base.

The reusable theorem `fixedBaseTranscendence` fixes the base before requesting a
sparse witness at each positive density. It proves the tail identities,
S-integrality and height bounds, applies the pinned Schmidt subspace theorem
twice, and rules out the resulting relations with a direct number-field gap
argument. The two marked nonzero intervals survive on the same frequent set.
The proof does not require witnesses uniform over all bases.

The AR construction proves the strict Pisot property and irreducibility, then
proves termination for the specified prefix `[a]`. It uses actual consecutive
returns and actual positioned overlaps in the fixed library's carriers. A
sequence of actual balanced pairs is aligned with the original word and the
shift by `|φ^(n+1+N)(a)|`. The interval endpoints, coverage, prefix density,
initial and later lower gaps, fixed-index upper endpoint bounds, and simultaneous
nonzero evaluations are all fields of a constructed `SparseMismatchWitness`.
They are not extra assumptions of the main theorem.

See [DECLARATIONS.md](DECLARATIONS.md) for the manuscript-to-Lean correspondence.
The mathematical entry point is `Main.lean`; no umbrella module is required.

## Formalization Notes

The 61 previously proved theorems are reused. Their eight original files remain
untouched. The annual-package copies change the namespace, module visibility,
exposure annotations and formatting; a normalization comparison checks that the
declarations and proof bodies are preserved. The target definition and its proof
remain in separate files; `Main.lean` supplies the complete proof.

Several implementation choices make the proof independent of unproved library
interfaces:

* The Avila–Delecroix spectral conclusion is proved directly using a weighted
  hyperplane contraction for the actual AR matrices. Unimodularity and the simple
  exceptional root then imply irreducibility.
* For the specified balanced-pair termination, the package locally proves the
  stronger positioned-overlap and bounded-factor statements in the unchanged
  fixed carriers. Selected Apache-2.0 proof bodies were adapted from the pinned
  development revision recorded in [DEPENDENCIES.md](DEPENDENCIES.md), then
  checked against the requested public baseline. An unmerged PR is not imported
  or treated as an axiom. The package does not claim to formalize Sirvent–Solomyak
  4.1(a) and 5.6 verbatim. It proves the specified `[a]` conclusion directly.
* The actual adjacent `aa` occurrence gives a positive Perron roof displacement
  equal to the length of `a`; symbolic shift length is not substituted for this
  real displacement. The pinned real-suspension theorem and its definitions were
  separately audited against the real translation action.
* Future descendant word lengths provide the quantitative absorption estimate.
  The recurrence needed to place the same actual pair twice is proved directly;
  no primitivity of the balanced-pair substitution is assumed. Only the
  fixed-index endpoint upper bound needed by the criterion is required.
* A normalized block uses exponents `-(i+1)`. Its exact value after trimming is
  `-t^(H+1) Q`, where `H` is the actual position and `t=β⁻¹`.
  `mismatchBlock_ne_zero_iff_unshifted` proves equivalence with the manuscript's
  unshifted block convention.
* The number-field gap argument handles the coefficients of the two subspace
  relations directly. It replaces, rather than assumes, the more general
  Laurent-polynomial gap lemma in the manuscript. Heights use the pinned
  library's relative normalization; the proof chooses its constants accordingly.

The scope is the exact main theorem and the supporting fixed-base criterion.
This is not a claim that every separately stated general lemma in the manuscript
has been transplanted with its maximal generality. In particular, the general
uniform-recurrence formulation and general Laurent-polynomial gap statement are
replaced by proved sufficient interfaces as listed in the correspondence table.
No nonperiodic S-adic theorem or uniform-witness strong-echo property is claimed.

## Reproduction

The package fixes Lean 4.36.0 and the dependency revisions in `lake-manifest.json`.
Dependency artifacts can be prepared with the usual Lake cache/build workflow.
The final local proof audit reuses those pinned artifacts and compiles every paper
module into a new empty directory:

```sh
python3 checks/verify.py --paperlib .lake/packages/PaperLib
```

This runs strict compilation, the unchanged upstream source checks, `runLinter`,
module-system and transitive-axiom checks, per-module kernel hygiene, and a closed
export of the main proof. `leanchecker` and `nanoda_bin` must be available for the
two independent replay stages. The script records exact commands, exit statuses,
source hashes and checker identities. It generates metadata from compiled objects
through the pinned upstream pre-commit implementation; it does not hand-enter an
axiom list.

If pinned dependencies are already prepared in a separate checkout, pass its path
with `--paperlib`. The optional `--dependency-env` JSON can select a read-only
cache environment; the old paper output is always removed from the search path.
See `VERIFICATION.md` and `DEPENDENCIES.md` for the recorded verification and cache provenance.

The existing exact regressions require only the Python standard library:

```sh
python3 checks/verify_examples.py --output /tmp/periodic-ar-examples.json
python3 checks/if2_exact_checks.py --output /tmp/periodic-ar-cancellation.json
```

They cover `012`, `0012`, `0123`, merged coding, negative digits and `β=1+i`.
They also preserve the countercheck in which two anchored discrepancy evaluations
vanish and a third survives. These computations check formulas, shifts and indices;
the infinite-word theorem is established by the Lean proof.

## Source & Attribution

Authors: **Chunqing Liu** and **Chuyu Liu**. The Lean code and accompanying
verification documentation are licensed under Apache-2.0; see `LICENSE`.
The revised manuscript is linked from the [work page](../README.md).
AI tools assisted the development and review.

Mathematical references:

* A. Avila and V. Delecroix, *Some monoids of Pisot matrices*, Theorem 1:
  <https://arxiv.org/abs/1506.03692>.
* V. F. Sirvent and B. Solomyak, *Pure discrete spectrum for one-dimensional
  substitution systems of Pisot type*, Theorems 4.1(a) and 5.6:
  <https://doi.org/10.4153/CMB-2002-062-3>.
* P. Kebis, F. Luca, J. Ouaknine, A. Scoones and J. Worrell, §§5–6 and §8:
  <https://doi.org/10.1017/etds.2026.10324>.
* The Liu–Liu real-suspension formalization at the exact PaperLib baseline:
  <https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum.lean>.

The manuscript distinguishes the previously established k-Bonacci algebraic-base
results and AR integer-base results from its full periodic-directive,
arbitrary-integer-coding, complex-algebraic-base statement. This package makes
no priority claim. It remains local: no push, PR or publication was performed.
