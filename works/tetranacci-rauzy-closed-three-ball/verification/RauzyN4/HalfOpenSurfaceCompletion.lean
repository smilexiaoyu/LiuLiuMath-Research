import RauzyN4.CompletionRegluingCertified
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
An explicit completion of a compact surface times a half-open interval.
The carrier is the SAME surface times the closed interval. The literal
inclusion is open and dense; only its upper face is added. Actual half-space
charts at this face are constructed from the surface charts and t ↦ 1-t.
-/
noncomputable section
open Set Topology Classical
open scoped Manifold

namespace RauzyN4.HalfOpenSurfaceCompletion
open CompletionGluing CompletionBoundaryCharts

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev ClosedInterval := Set.Icc (0 : ℝ) 1
abbrev HalfOpenInterval := Set.Ico (0 : ℝ) 1
abbrev NonnegativeRay := Set.Ici (0 : ℝ)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev H3 := EuclideanHalfSpace 3

def intervalInclusion : HalfOpenInterval → ClosedInterval :=
  fun t => ⟨t.val, t.property.1, t.property.2.le⟩

theorem intervalInclusion_openEmbedding : IsOpenEmbedding intervalInclusion := by
  apply Topology.IsOpenEmbedding.inclusion
    (show Ico (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 from fun _ ht => ⟨ht.1, ht.2.le⟩)
  have he : (Subtype.val : ClosedInterval → ℝ) ⁻¹' Ico (0 : ℝ) 1 =
      {t : ClosedInterval | t.val < 1} := by
    ext t
    exact and_iff_right t.property.1
  rw [he]
  exact isOpen_lt continuous_subtype_val continuous_const

theorem intervalInclusion_dense : DenseRange intervalInclusion := by
  intro t
  apply closure_subtype.mpr
  have he : (Subtype.val : ClosedInterval → ℝ) '' range intervalInclusion =
      Ico (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact z.property
    · intro hx
      exact ⟨intervalInclusion ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  change t.val ∈ closure ((Subtype.val : ClosedInterval → ℝ) '' range intervalInclusion)
  rw [he, closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
  exact t.property

def upperHalfChart : OpenPartialHomeomorph ClosedInterval NonnegativeRay where
  toFun t := ⟨1 - t.val, sub_nonneg.mpr t.property.2⟩
  invFun r := ⟨max 0 (1 - r.val), le_max_left _ _,
    max_le (by norm_num) (sub_le_self 1 r.property)⟩
  source := {t | 0 < t.val}
  target := {r | r.val < 1}
  map_source' := by
    intro t ht
    change 0 < t.val at ht
    change 1 - t.val < 1
    linarith
  map_target' := by
    intro r hr
    change 0 < max 0 (1 - r.val)
    exact lt_of_lt_of_le (sub_pos.mpr hr) (le_max_right _ _)
  left_inv' := by
    intro t ht
    apply Subtype.ext
    change max 0 (1 - (1 - t.val)) = t.val
    rw [sub_sub_cancel, max_eq_right t.property.1]
  right_inv' := by
    intro r hr
    apply Subtype.ext
    change 1 - max 0 (1 - r.val) = r.val
    rw [max_eq_right (sub_nonneg.mpr hr.le)]
    ring
  open_source := isOpen_lt continuous_const continuous_subtype_val
  open_target := isOpen_lt continuous_subtype_val continuous_const
  continuousOn_toFun :=
    ((continuous_const.sub continuous_subtype_val).subtype_mk _).continuousOn
  continuousOn_invFun :=
    ((continuous_const.max (continuous_const.sub continuous_subtype_val)).subtype_mk _).continuousOn

def halfSpaceHomeomorph : (E2 × NonnegativeRay) ≃ₜ H3 where
  toFun x := ⟨!₂[x.2.val, x.1 0, x.1 1], x.2.property⟩
  invFun y := (!₂[y.val 1, y.val 2], ⟨y.val 0, y.property⟩)
  left_inv x := by
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtype_val.comp continuous_snd
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst
  continuous_invFun := by
    apply Continuous.prodMk
    · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
        continuous_subtype_val).subtype_mk _

theorem halfSpaceHomeomorph_height (x : E2 × NonnegativeRay) :
    (halfSpaceHomeomorph x).val 0 = x.2.val := rfl

variable (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]

def root : S × HalfOpenInterval → S × ClosedInterval :=
  Prod.map id intervalInclusion

theorem root_openEmbedding : IsOpenEmbedding (root S) :=
  IsOpenEmbedding.id.prodMap intervalInclusion_openEmbedding

theorem root_dense : DenseRange (root S) :=
  Function.surjective_id.denseRange.prodMap intervalInclusion_dense

def completion : Completion (S × HalfOpenInterval) where
  Carrier := S × ClosedInterval
  topology := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  inclusion := ⟨root S, (root_openEmbedding S).continuous⟩
  open_embedding := root_openEmbedding S
  dense := root_dense S

theorem completion_core : (completion S).core =
    {x : S × ClosedInterval | x.2.val < 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2.property.2
  · intro hx
    exact ⟨(x.1, ⟨x.2.val, x.2.property.1, hx⟩), rfl⟩

variable [ChartedSpace E2 S]

theorem boundary_charts : BoundaryCharts halfInterior (completion S) := by
  intro x hx
  have htop : x.2.val = 1 := by
    have hn : ¬ x.2.val < 1 := fun h => hx ((completion_core S).symm.subset h)
    exact le_antisymm x.2.property.2 (not_lt.mp hn)
  let e := (chartAt E2 x.1).prod upperHalfChart
  let q := e.trans halfSpaceHomeomorph.toOpenPartialHomeomorph
  refine ⟨q, ?_, ?_⟩
  · refine ⟨⟨mem_chart_source E2 x.1, ?_⟩, mem_univ _⟩
    change 0 < x.2.val
    rw [htop]
    norm_num
  · intro y hy
    rw [completion_core]
    change y.2.val < 1 ↔
      0 < (halfSpaceHomeomorph ((chartAt E2 x.1) y.1, upperHalfChart y.2)).val 0
    rw [halfSpaceHomeomorph_height]
    change y.2.val < 1 ↔ 0 < 1 - y.2.val
    exact sub_pos.symm

theorem halfOpenProduct_hasBoundaryCompletion : HasBoundaryCompletion (S × HalfOpenInterval) :=
  ⟨completion S, boundary_charts S⟩

theorem transport_product_completion {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ (S × HalfOpenInterval)) : HasBoundaryCompletion X :=
  ⟨(completion S).along e,
    boundaryCharts_along halfInterior (completion S) e (boundary_charts S)⟩

end RauzyN4.HalfOpenSurfaceCompletion
