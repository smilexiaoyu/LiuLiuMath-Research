/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Spectral core for the S3-cover construction.  This file does not identify a
tiling hull with a CW inverse limit and does not assert the full counterexample.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.Dynamics.Ergodic.Function

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace LiuLiuMath.Pisot79.Spectral

section Linear

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A joint eigenvector equation, allowing the zero vector. -/
def JointEigen (U : ι → E →L[ℂ] E) (χ : ι → ℂ) (v : E) : Prop :=
  ∀ t, U t v = χ t • v

/-- Nonzero joint eigenvectors with everywhere nonzero eigenvalues. -/
def JointEigenvectors (U : ι → E →L[ℂ] E) : Set E :=
  {v | v ≠ 0 ∧ ∃ χ : ι → ℂ, (∀ t, χ t ≠ 0) ∧ JointEigen U χ v}

/-- The standard simplicity property of joint eigenspaces. -/
def SimpleJointEigenspaces (U : ι → E →L[ℂ] E) : Prop :=
  ∀ χ : ι → ℂ, (∀ t, χ t ≠ 0) →
    ∀ v : E, v ≠ 0 → JointEigen U χ v →
      ∀ w : E, JointEigen U χ w → ∃ c : ℂ, w = c • v

/-- A symmetry commuting with the dynamics preserves every joint eigenspace. -/
theorem jointEigen_symmetry
    (U : ι → E →L[ℂ] E) (S : E →L[ℂ] E)
    (hS : ∀ t, (U t).comp S = S.comp (U t))
    {χ : ι → ℂ} {v : E} (hv : JointEigen U χ v) :
    JointEigen U χ (S v) := by
  intro t
  have hc := congrArg (fun F : E →L[ℂ] E => F v) (hS t)
  change U t (S v) = S (U t v) at hc
  rw [hc, hv t, map_smul]

/-- Dense simple eigenvectors force all bounded linear symmetries to commute. -/
theorem commuting_symmetries_of_dense_eigenvectors
    (U : ι → E →L[ℂ] E)
    (hsimple : SimpleJointEigenspaces U)
    (hdense : Dense (Submodule.span ℂ (JointEigenvectors U) : Set E))
    (S T : E →L[ℂ] E)
    (hS : ∀ t, (U t).comp S = S.comp (U t))
    (hT : ∀ t, (U t).comp T = T.comp (U t)) :
    S.comp T = T.comp S := by
  apply ContinuousLinearMap.ext_on hdense
  rintro v ⟨hv, χ, hχ, he⟩
  obtain ⟨a, ha⟩ := hsimple χ hχ v hv he (S v)
    (jointEigen_symmetry U S hS he)
  obtain ⟨b, hb⟩ := hsimple χ hχ v hv he (T v)
    (jointEigen_symmetry U T hT he)
  change S (T v) = T (S v)
  calc
    S (T v) = b • (a • v) := by rw [hb, map_smul, ha]
    _ = a • (b • v) := smul_comm b a v
    _ = T (S v) := by rw [ha, map_smul, hb]

/-- A noncommuting pair of symmetries obstructs dense simple point spectrum. -/
theorem not_dense_of_noncommuting_symmetries
    (U : ι → E →L[ℂ] E)
    (hsimple : SimpleJointEigenspaces U)
    (S T : E →L[ℂ] E)
    (hS : ∀ t, (U t).comp S = S.comp (U t))
    (hT : ∀ t, (U t).comp T = T.comp (U t))
    (hne : S.comp T ≠ T.comp S) :
    ¬ Dense (Submodule.span ℂ (JointEigenvectors U) : Set E) := by
  intro hdense
  exact hne (commuting_symmetries_of_dense_eigenvectors U hsimple hdense S T hS hT)

/-- Even without pure point spectrum, symmetries commute on the closed point-spectrum subspace. -/
theorem symmetries_commute_on_eigenvector_closure
    (U : ι → E →L[ℂ] E)
    (hsimple : SimpleJointEigenspaces U)
    (S T : E →L[ℂ] E)
    (hS : ∀ t, (U t).comp S = S.comp (U t))
    (hT : ∀ t, (U t).comp T = T.comp (U t))
    {v : E} (hv : v ∈ closure (Submodule.span ℂ (JointEigenvectors U) : Set E)) :
    S (T v) = T (S v) := by
  have heq : Set.EqOn (S.comp T) (T.comp S) (JointEigenvectors U) := by
    rintro w ⟨hw, χ, hχ, he⟩
    obtain ⟨a, ha⟩ := hsimple χ hχ w hw he (S w)
      (jointEigen_symmetry U S hS he)
    obtain ⟨b, hb⟩ := hsimple χ hχ w hw he (T w)
      (jointEigen_symmetry U T hT he)
    change S (T w) = T (S w)
    calc
      S (T w) = b • (a • w) := by rw [hb, map_smul, ha]
      _ = a • (b • w) := smul_comm b a w
      _ = T (S w) := by rw [ha, map_smul, hb]
  exact ContinuousLinearMap.eqOn_closure_span heq hv

/-- A concrete vector on which two symmetries fail to commute is outside the pure point subspace. -/
theorem not_mem_eigenvector_closure_of_noncommuting_on
    (U : ι → E →L[ℂ] E)
    (hsimple : SimpleJointEigenspaces U)
    (S T : E →L[ℂ] E)
    (hS : ∀ t, (U t).comp S = S.comp (U t))
    (hT : ∀ t, (U t).comp T = T.comp (U t))
    (v : E) (hne : S (T v) ≠ T (S v)) :
    v ∉ closure (Submodule.span ℂ (JointEigenvectors U) : Set E) := by
  intro hv
  exact hne (symmetries_commute_on_eigenvector_closure U hsimple S T hS hT hv)

variable {κ F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A bounded intertwiner maps the closed joint point-spectrum subspace into the
target point-spectrum subspace, including when an eigenvector maps to zero.
The restriction map permits restriction from an R² action to its horizontal R action. -/
theorem intertwiner_maps_eigenvector_closure
    (U : ι → E →L[ℂ] E) (V : κ → F →L[ℂ] F) (restrict : κ → ι)
    (L : E →L[ℂ] F)
    (hL : ∀ t, (V t).comp L = L.comp (U (restrict t)))
    {v : E} (hv : v ∈ closure (Submodule.span ℂ (JointEigenvectors U) : Set E)) :
    L v ∈ closure (Submodule.span ℂ (JointEigenvectors V) : Set F) := by
  let P : Submodule ℂ F := (Submodule.span ℂ (JointEigenvectors V)).topologicalClosure
  have hspan : Submodule.span ℂ (JointEigenvectors U) ≤ P.comap L.toLinearMap := by
    apply Submodule.span_le.2
    rintro w ⟨hw, χ, hχ, he⟩
    change L w ∈ P
    by_cases hz : L w = 0
    · rw [hz]
      exact P.zero_mem
    · change L w ∈ closure (Submodule.span ℂ (JointEigenvectors V) : Set F)
      apply subset_closure
      apply Submodule.subset_span
      refine ⟨hz, (fun t => χ (restrict t)), (fun t => hχ (restrict t)), ?_⟩
      intro t
      have hc := congrArg (fun A : E →L[ℂ] F => A w) (hL t)
      change V t (L w) = L (U (restrict t) w) at hc
      rw [hc, he (restrict t), map_smul]
  have hset : (Submodule.span ℂ (JointEigenvectors U) : Set E) ⊆
      L ⁻¹' closure (Submodule.span ℂ (JointEigenvectors V) : Set F) := by
    intro w hw
    exact hspan hw
  exact (closure_minimal hset (isClosed_closure.preimage L.continuous)) hv

end Linear

section ErgodicFunctions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [VAdd ℝ Ω] [ErgodicVAdd ℝ Ω μ]

/-- A measurable invariant complex function for an ergodic real action is constant a.e. -/
theorem invariant_ae_eq_const
    {f : Ω → ℂ} (hfm : AEMeasurable f μ)
    (hinv : ∀ t : ℝ, (fun x => f (t +ᵥ x)) =ᵐ[μ] f) :
    ∃ c : ℂ, f =ᵐ[μ] fun _ => c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet ?_
  intro A hA
  have h : EventuallyEmptyOrUniv (f ⁻¹' A) (ae μ) := by
    apply MeasureTheory.aeconst_of_forall_preimage_vadd_ae_eq ℝ
      (hfm.nullMeasurable hA)
    intro t
    exact ((hinv t).mono fun x hx => by simp only [Set.mem_preimage, hx]).set_eq
  exact eventuallyEmptyOrUniv_iff.1 h

/-- A nonzero measurable eigenfunction of an ergodic real action is nonzero a.e. -/
theorem eigenfunction_ae_ne_zero
    {f : Ω → ℂ} (hfm : AEMeasurable f μ)
    {χ : ℝ → ℂ} (hχ : ∀ t, χ t ≠ 0)
    (heig : ∀ t : ℝ, (fun x => f (t +ᵥ x)) =ᵐ[μ] fun x => χ t * f x)
    (hne : ¬ f =ᵐ[μ] fun _ => 0) :
    ∀ᵐ x ∂μ, f x ≠ 0 := by
  have hzero : EventuallyEmptyOrUniv {x | f x = 0} (ae μ) := by
    apply MeasureTheory.aeconst_of_forall_preimage_vadd_ae_eq ℝ
      (hfm.nullMeasurable (measurableSet_singleton (0 : ℂ)))
    intro t
    exact ((heig t).mono fun x hx => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hx, mul_eq_zero, hχ t,
        false_or]).set_eq
  rcases eventuallyEmptyOrUniv_iff.1 hzero with hzero | hnonzero
  · exact (hne hzero).elim
  · exact hnonzero

/-- Simplicity of complex eigenfunctions proved from genuine action ergodicity. -/
theorem ergodic_eigenfunctions_proportional
    {f g : Ω → ℂ} (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    {χ : ℝ → ℂ} (hχ : ∀ t, χ t ≠ 0)
    (hf : ∀ t : ℝ, (fun x => f (t +ᵥ x)) =ᵐ[μ] fun x => χ t * f x)
    (hg : ∀ t : ℝ, (fun x => g (t +ᵥ x)) =ᵐ[μ] fun x => χ t * g x)
    (hgne : ¬ g =ᵐ[μ] fun _ => 0) :
    ∃ c : ℂ, f =ᵐ[μ] fun x => c * g x := by
  have hnz := eigenfunction_ae_ne_zero hgm hχ hg hgne
  have hratio : ∀ t : ℝ,
      (fun x => f (t +ᵥ x) / g (t +ᵥ x)) =ᵐ[μ] fun x => f x / g x := by
    intro t
    filter_upwards [hf t, hg t] with x hfx hgx
    rw [hfx, hgx]
    exact mul_div_mul_left (f x) (g x) (hχ t)
  obtain ⟨c, hc⟩ := invariant_ae_eq_const (hfm.div hgm) hratio
  refine ⟨c, ?_⟩
  filter_upwards [hc, hnz] with x hcx hnx
  exact (div_eq_iff hnx).mp hcx

end ErgodicFunctions

section ActualL2

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [AddAction ℝ Ω] [MeasurableConstVAdd ℝ Ω] [ErgodicVAdd ℝ Ω μ]

/-- The actual composition operator on complex `Lp` with exponent two. -/
def koopman (t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Ω => t +ᵥ x)
    (measurePreserving_vadd t μ)).toContinuousLinearMap

theorem koopman_jointEigen_ae
    {χ : ℝ → ℂ} {v : Lp ℂ 2 μ} (hv : JointEigen (koopman μ) χ v) (t : ℝ) :
    (fun x => v (t +ᵥ x)) =ᵐ[μ] fun x => χ t * v x := by
  filter_upwards [Lp.coeFn_compMeasurePreserving v (measurePreserving_vadd t μ),
    Lp.coeFn_smul (χ t) v] with x hc hs
  calc
    v (t +ᵥ x) = (koopman μ t v) x := hc.symm
    _ = (χ t • v) x := congrArg (fun w : Lp ℂ 2 μ => w x) (hv t)
    _ = χ t * v x := hs

/-- Ergodicity, not a postulated multiplicity condition, gives simplicity on actual complex L². -/
theorem koopman_simple_joint_eigenspaces : SimpleJointEigenspaces (koopman μ) := by
  intro χ hχ v hv he w hw
  have hvnz : ¬ (v : Ω → ℂ) =ᵐ[μ] fun _ => 0 := by
    intro hz
    apply hv
    apply Lp.ext
    exact hz.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)).symm
  obtain ⟨c, hc⟩ := ergodic_eigenfunctions_proportional
    (Lp.aestronglyMeasurable w).aemeasurable (Lp.aestronglyMeasurable v).aemeasurable hχ
    (koopman_jointEigen_ae μ hw) (koopman_jointEigen_ae μ he) hvnz
  refine ⟨c, Lp.ext ?_⟩
  exact hc.trans (Lp.coeFn_smul c v).symm

/-- On genuine complex L² of an ergodic real action, noncommuting symmetries prohibit
dense joint eigenvectors.  No non-pure-spectrum assumption occurs in this theorem. -/
theorem actual_L2_not_dense_of_noncommuting_symmetries
    (S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hS : ∀ t, (koopman μ t).comp S = S.comp (koopman μ t))
    (hT : ∀ t, (koopman μ t).comp T = T.comp (koopman μ t))
    (hne : S.comp T ≠ T.comp S) :
    ¬ Dense (Submodule.span ℂ (JointEigenvectors (koopman μ)) : Set (Lp ℂ 2 μ)) :=
  not_dense_of_noncommuting_symmetries (koopman μ)
    (koopman_simple_joint_eigenspaces μ) S T hS hT hne

/-- Concrete-vector version on genuine complex L² of an ergodic real action. -/
theorem actual_L2_vector_not_mem_eigenvector_closure
    (S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hS : ∀ t, (koopman μ t).comp S = S.comp (koopman μ t))
    (hT : ∀ t, (koopman μ t).comp T = T.comp (koopman μ t))
    (v : Lp ℂ 2 μ) (hne : S (T v) ≠ T (S v)) :
    v ∉ closure (Submodule.span ℂ (JointEigenvectors (koopman μ)) : Set (Lp ℂ 2 μ)) :=
  not_mem_eigenvector_closure_of_noncommuting_on (koopman μ)
    (koopman_simple_joint_eigenspaces μ) S T hS hT v hne

end ActualL2

end LiuLiuMath.Pisot79.Spectral

#print axioms LiuLiuMath.Pisot79.Spectral.commuting_symmetries_of_dense_eigenvectors
#print axioms LiuLiuMath.Pisot79.Spectral.ergodic_eigenfunctions_proportional
#print axioms LiuLiuMath.Pisot79.Spectral.actual_L2_not_dense_of_noncommuting_symmetries
#print axioms LiuLiuMath.Pisot79.Spectral.actual_L2_vector_not_mem_eigenvector_closure
#print axioms LiuLiuMath.Pisot79.Spectral.intertwiner_maps_eigenvector_closure
