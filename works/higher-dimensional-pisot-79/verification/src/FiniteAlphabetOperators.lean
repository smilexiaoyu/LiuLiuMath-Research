/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Finite alphabets eliminate the analytic quasi-compactness hypothesis in the
primitive recognizable substitution unique-ergodicity theorem. This file does
not assert recognizability of the concrete example.
-/
import PaperLib.Dynamics.SymbolicDynamics.CompactSubstitution
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.Ergodicity

open MeasureTheory SymbolicDynamics.FullShift
open TauCeti TauCeti.Complexification

variable {A : Type*} [TopologicalSpace A] [Finite A] [DiscreteTopology A]

omit [DiscreteTopology A] in
theorem finiteDimensional_continuousMap : FiniteDimensional ℝ C(A, ℝ) := by
  let : Fintype A := Fintype.ofFinite A
  exact FiniteDimensional.of_injective (ContinuousMap.coeFnLinearMap ℝ)
    ContinuousMap.coe_injective

theorem finiteDimensional_complexification_continuousMap :
    FiniteDimensional ℂ (Complexification C(A, ℝ)) := by
  let : FiniteDimensional ℝ C(A, ℝ) := finiteDimensional_continuousMap
  let : FiniteDimensional ℝ (Complexification C(A, ℝ)) :=
    FiniteDimensional.of_injective
      (Complexification.equivProd C(A, ℝ)).toLinearMap
      (Complexification.equivProd C(A, ℝ)).injective
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _

/-- On a finite alphabet the normalized substitution operator is compact, hence
quasi-compact; no spectral property of the counting matrix is assumed. -/
theorem finiteAlphabet_quasiCompact (ρ : A → List A) (hρ : Continuous ρ) :
    (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator := by
  let : FiniteDimensional ℂ (Complexification C(A, ℝ)) :=
    finiteDimensional_complexification_continuousMap
  apply ContinuousLinearMap.IsQuasiCompactOperator.of_isCompactOperator
  have hid : IsCompactOperator (id : Complexification C(A, ℝ) →
      Complexification C(A, ℝ)) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  exact hid.comp_clm _

#print axioms finiteAlphabet_quasiCompact

end LiuLiuMath.Pisot79.Ergodicity
