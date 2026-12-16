import RauzyN4.WalledArcPartialDouble

/-! The two actual rim arcs of the doubled disk retain their whole
original parameter, lie on the specified sides, and meet the actual
seam exactly at the original two endpoints. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism

namespace RauzyN4.WalledArcPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance : DecidableEq E3 := Classical.decEq _
local instance : DecidableEq DoubleSpace := Classical.decEq _

private theorem image_inter_of_injOn
    {E F : Type*} {f : E → F} {U S T : Set E}
    (hf : InjOn f U) (hS : S ⊆ U) (hT : T ⊆ U) :
    f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    have he : y = x := hf (hT hy) (hS hx) hyx
    exact ⟨x, ⟨hx, he ▸ hy⟩, rfl⟩

namespace Data

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} (R : Data D B)

def firstArc : Set DoubleSpace := R.double.first '' (B.parameter '' Icc (0 : ℝ) 1)
def secondArc : Set DoubleSpace := R.double.second '' (B.parameter '' Icc (0 : ℝ) 1)
def firstParameter : ℝ → DoubleSpace := R.double.first ∘ B.parameter
def secondParameter : ℝ → DoubleSpace := R.double.second ∘ B.parameter
def endpoint0 : DoubleSpace := R.double.first B.a
def endpoint1 : DoubleSpace := R.double.first B.b

theorem original_arc_subset : B.parameter '' Icc (0 : ℝ) 1 ⊆ R.carrier.space :=
  B.boundary.trans ((boundaryComplex_space_subset 3 D.carrier).trans
    R.carrier_subdivision.space_eq.symm.subset)

theorem original_a_early : B.a ∈ R.early.space :=
  R.early_subdivision.space_eq.symm.subset
    (boundaryComplex_space_subset 2 D.early B.a_boundary)

theorem original_b_early : B.b ∈ R.early.space :=
  R.early_subdivision.space_eq.symm.subset
    (boundaryComplex_space_subset 2 D.early B.b_boundary)

theorem first_embedding : IsPLHomeomorphOn R.firstParameter (Icc (0 : ℝ) 1) R.firstArc :=
  B.embedding.trans (R.double.first_pl.restrict
    (B.embedding.isPiecewiseAffineOn.isPolyhedron_image isHPolytope_Icc.isPolyhedron)
    R.original_arc_subset)

theorem second_embedding : IsPLHomeomorphOn R.secondParameter (Icc (0 : ℝ) 1) R.secondArc :=
  B.embedding.trans (R.double.second_pl.restrict
    (B.embedding.isPiecewiseAffineOn.isPolyhedron_image isHPolytope_Icc.isPolyhedron)
    R.original_arc_subset)

theorem first_side : R.firstArc ⊆ R.double.positive.space := by
  rintro z ⟨x, hx, rfl⟩
  exact R.double.first_pl.bijOn.mapsTo (R.original_arc_subset hx)

theorem second_side : R.secondArc ⊆ R.double.negative.space := by
  rintro z ⟨x, hx, rfl⟩
  exact R.double.second_pl.bijOn.mapsTo (R.original_arc_subset hx)

theorem first_zero : R.firstParameter 0 = R.endpoint0 := congrArg R.double.first B.zero
theorem first_one : R.firstParameter 1 = R.endpoint1 := congrArg R.double.first B.one

theorem second_zero : R.secondParameter 0 = R.endpoint0 :=
  (congrArg R.double.second B.zero).trans (R.double.agree R.original_a_early).symm

theorem second_one : R.secondParameter 1 = R.endpoint1 :=
  (congrArg R.double.second B.one).trans (R.double.agree R.original_b_early).symm

theorem endpoints_distinct : R.endpoint0 ≠ R.endpoint1 := by
  intro he
  exact B.distinct (R.double.first_pl.bijOn.injOn
    (R.double.seam_source_subset R.original_a_early)
    (R.double.seam_source_subset R.original_b_early) he)

theorem first_seam : R.firstArc ∩ R.double.seam.space = {R.endpoint0, R.endpoint1} := by
  change R.double.first '' (B.parameter '' Icc (0 : ℝ) 1) ∩ R.double.seam.space = _
  rw [R.double.seam_first, ← image_inter_of_injOn R.double.first_pl.bijOn.injOn
    R.original_arc_subset R.double.seam_source_subset,
    R.early_subdivision.space_eq, B.early_trace, image_pair]
  rfl

theorem second_seam : R.secondArc ∩ R.double.seam.space = {R.endpoint0, R.endpoint1} := by
  change R.double.second '' (B.parameter '' Icc (0 : ℝ) 1) ∩ R.double.seam.space = _
  rw [R.double.seam_second, ← image_inter_of_injOn R.double.second_pl.bijOn.injOn
    R.original_arc_subset R.double.seam_source_subset,
    R.early_subdivision.space_eq, B.early_trace, image_pair,
    ← R.double.agree R.original_a_early, ← R.double.agree R.original_b_early]
  rfl

theorem endpoint0_boundary : R.endpoint0 ∈ (boundaryComplex 2 R.double.seam).space := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite R.early.faces := R.finite_early.to_subtype
  letI : Finite R.double.seam.faces := R.double.seam_finite.to_subtype
  have hbd : (boundaryComplex 2 R.early).space = (boundaryComplex 2 D.early).space :=
    boundaryComplex_space_of_isSubdivision D.early R.early D.early_manifold R.early_subdivision
  rw [boundaryComplex_space_of_isPLHomeomorphOn R.early R.double.seam
    (D.early_manifold.of_isSubdivision R.early_subdivision) R.double.seam_pl]
  exact ⟨B.a, hbd.symm.subset B.a_boundary, rfl⟩

theorem endpoint1_boundary : R.endpoint1 ∈ (boundaryComplex 2 R.double.seam).space := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite R.early.faces := R.finite_early.to_subtype
  letI : Finite R.double.seam.faces := R.double.seam_finite.to_subtype
  have hbd : (boundaryComplex 2 R.early).space = (boundaryComplex 2 D.early).space :=
    boundaryComplex_space_of_isSubdivision D.early R.early D.early_manifold R.early_subdivision
  rw [boundaryComplex_space_of_isPLHomeomorphOn R.early R.double.seam
    (D.early_manifold.of_isSubdivision R.early_subdivision) R.double.seam_pl]
  exact ⟨B.b, hbd.symm.subset B.b_boundary, rfl⟩

theorem disk_proper : R.disk ∩ (boundaryComplex 3 R.double.complex).space =
    R.parameter '' stdSimplexBoundary 2 := R.proper.trans R.rim.symm

theorem rim_arcs : R.parameter '' stdSimplexBoundary 2 = R.firstArc ∪ R.secondArc := R.rim

end Data
end RauzyN4.WalledArcPartialDouble
