/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Incidence
public import Papers.periodic_ar_algebraic_transcendence.Occurrence
public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.Basic

/-!
# The periodic AR word in the existing PaperLib substitution carriers

The old finite-word proofs are imported unchanged. This module identifies their
word action, column incidence, prefix limit, and actual `aa` occurrence with the
public PaperLib definitions. Positivity and primitivity are proved here. No
strict Pisot assertion or balanced-pair termination assertion is assumed.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

variable {A : Type*} [DecidableEq A]

/-- The actual letter images of the rightmost-first periodic AR composition. -/
@[expose] def arSubstitution (p : List A) : A → List A := fun i => morphism p [i]

/-- PaperLib's extension of the letter images is the previously proved word action. -/
theorem applyWord_arSubstitution (p : List A) (w : List A) :
    SymbolicDynamics.Substitution.applyWord (arSubstitution p) w = morphism p w :=
  (morphism_eq_flatMap p w).symm

/-- Function equality lets the same bridge be used inside arbitrary iterates. -/
theorem applyWord_arSubstitution_eq (p : List A) :
    SymbolicDynamics.Substitution.applyWord (arSubstitution p) = morphism p :=
  funext (applyWord_arSubstitution p)

/-- PaperLib counts letter images in rows; the paper counts them in columns. -/
theorem incidenceMatrix_int_arSubstitution (p : List A) :
    (SymbolicDynamics.Substitution.incidenceMatrix (arSubstitution p)).map
        (Nat.cast : ℕ → ℤ) = (incidence p).transpose := by
  ext i j
  rfl

/-- Every periodic AR letter image is nonempty, even without the coverage hypothesis. -/
theorem arSubstitution_isNonErasing (p : List A) :
    SymbolicDynamics.Substitution.IsNonErasing (arSubstitution p) := by
  intro i
  exact List.length_pos_iff.mp (morphism_length_pos p (w := [i]) Nat.one_pos)

/-- Alphabet coverage gives positivity of the actual row-count matrix itself. -/
theorem arSubstitution_incidence_positive {p : List A} (hcov : ∀ i, i ∈ p) :
    ((SymbolicDynamics.Substitution.incidenceMatrix (arSubstitution p)).map
      (Nat.cast : ℕ → ℤ)).IsStrictlyPositive := by
  rw [incidenceMatrix_int_arSubstitution]
  intro i j
  exact incidence_pos hcov j i

variable [Fintype A]

/-- The public PaperLib primitive-substitution predicate follows with power one. -/
theorem arSubstitution_isPrimitive {p : List A} (hcov : ∀ i, i ∈ p) :
    SymbolicDynamics.Substitution.IsPrimitive (arSubstitution p) :=
  ⟨arSubstitution_isNonErasing p, (arSubstitution_incidence_positive hcov).isPrimitive⟩

/-- Unimodularity in the public row convention. -/
theorem arSubstitution_incidence_det (p : List A) :
    ((SymbolicDynamics.Substitution.incidenceMatrix (arSubstitution p)).map
      (Nat.cast : ℕ → ℤ)).det = 1 := by
  rw [incidenceMatrix_int_arSubstitution, Matrix.det_transpose, incidence_det]

/-- The public incidence matrix is the reversed product of transposed elementary matrices. -/
theorem arSubstitution_row_product (p : List A) :
    (SymbolicDynamics.Substitution.incidenceMatrix (arSubstitution p)).map
        (Nat.cast : ℕ → ℤ) =
      (p.reverse.map (fun c => (elementary c).transpose)).prod :=
  row_count_product p

variable {a : A} {tail : List A}

/-- The existing prefix-limit hypotheses imply PaperLib's precise prolongability predicate. -/
theorem arSubstitution_isProlongableAt
    (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail) :
    SymbolicDynamics.Substitution.IsProlongableAt (arSubstitution (a :: tail)) a := by
  obtain ⟨v, hv, he⟩ := proper_extension hcard hcov
  refine ⟨arSubstitution_isNonErasing _, ?_, ?_⟩
  · change (morphism (a :: tail) [a]).head? = some a
    rw [he]
    rfl
  · change 2 ≤ (morphism (a :: tail) [a]).length
    rw [he, List.length_append, List.length_singleton]
    omega

/-- The previously formalized prefix limit is the existing PaperLib canonical fixed point. -/
theorem arLimit_eq_prolongFixedPoint
    (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    {u : ℕ → A} (hu : IsLimitWord (a :: tail) a u) :
    u = SymbolicDynamics.Substitution.prolongFixedPoint (arSubstitution (a :: tail)) a := by
  funext k
  have hg := iterate_length_gt hcard hcov k
  have hk : k < ((SymbolicDynamics.Substitution.applyWord
      (arSubstitution (a :: tail)))^[k] [a]).length := by
    simpa only [applyWord_arSubstitution_eq] using hg
  have hp := SymbolicDynamics.Substitution.prolongFixedPoint_eq_getElem
    (arSubstitution_isProlongableAt hcard hcov) hk
  exact (hu k k hg).trans (by simpa only [applyWord_arSubstitution_eq] using hp.symm)

/-- The fixed-point equation holds in the public, block-indexed PaperLib carrier. -/
theorem arLimit_isFixedPoint
    (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    {u : ℕ → A} (hu : IsLimitWord (a :: tail) a u) :
    SymbolicDynamics.Substitution.IsFixedPoint (arSubstitution (a :: tail)) u := by
  rw [arLimit_eq_prolongFixedPoint hcard hcov hu]
  exact SymbolicDynamics.Substitution.isFixedPoint_prolongFixedPoint
    (arSubstitution_isProlongableAt hcard hcov)

/-- Uniform recurrence is inherited for the actual limit word, with no pair-lift primitivity. -/
theorem arLimit_isUniformlyRecurrentOneSided
    (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    {u : ℕ → A} (hu : IsLimitWord (a :: tail) a u) :
    InfiniteWord.IsUniformlyRecurrentOneSided u :=
  (arSubstitution_isPrimitive hcov).isUniformlyRecurrentOneSided_of_isFixedPoint
    (arLimit_isFixedPoint hcard hcov hu)

end

public section

variable {A : Type*}

/-- The old indexed-occurrence relation agrees exactly with the public finite slice. -/
theorem occursAt_iff_infSlice {u : ℕ → A} {r : ℕ} {w : List A} :
    Papers.periodic_ar_algebraic_transcendence.OccursAt u r w ↔
      InfiniteWord.infSlice u r w.length = w := by
  constructor
  · intro h
    apply List.ext_getElem
    · exact InfiniteWord.length_infSlice u r w.length
    · intro j hj hw
      rw [InfiniteWord.getElem_infSlice]
      exact h j hw
  · intro h j hj
    have hj' : j < (InfiniteWord.infSlice u r w.length).length := by simpa using hj
    simpa only [h] using (InfiniteWord.getElem_infSlice u r w.length j hj').symm

/-- Prefix agreement is equality of the actual zero-based finite slice. -/
theorem wordPrefix_iff_infSlice {u : ℕ → A} {w : List A} :
    Papers.periodic_ar_algebraic_transcendence.WordPrefix w u ↔
      InfiniteWord.infSlice u 0 w.length = w := by
  simpa only [Papers.periodic_ar_algebraic_transcendence.OccursAt,
    Papers.periodic_ar_algebraic_transcendence.WordPrefix, Nat.zero_add] using
    (occursAt_iff_infSlice (u := u) (r := 0) (w := w))

variable [DecidableEq A] [Fintype A] {a : A} {tail : List A}

/-- The specified `aa` occurs at `|φ(a)|-1`, expressed in the actual PaperLib word carrier. -/
theorem aa_infSlice_at_return
    (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    {u : ℕ → A} (hu : Papers.periodic_ar_algebraic_transcendence.IsLimitWord (a :: tail) a u) :
    InfiniteWord.infSlice u ((arSubstitution (a :: tail) a).length - 1) 2 = [a, a] :=
  occursAt_iff_infSlice.mp (Papers.periodic_ar_algebraic_transcendence.aa_at_return hcard hcov hu)

/-- In particular the required adjacent same-type tiles arise from a true factor of `u`. -/
theorem aa_mem_oneSidedWordFactors
    (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    {u : ℕ → A} (hu : Papers.periodic_ar_algebraic_transcendence.IsLimitWord (a :: tail) a u) :
    [a, a] ∈ InfiniteWord.oneSidedWordFactors u :=
  ⟨(arSubstitution (a :: tail) a).length - 1, aa_infSlice_at_return hcard hcov hu⟩

end

end Papers.periodic_ar_algebraic_transcendence
