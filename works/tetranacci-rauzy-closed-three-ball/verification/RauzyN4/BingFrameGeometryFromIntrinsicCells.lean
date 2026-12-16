import RauzyN4.BingLiteralPLFrameRealization
import DifferentialGeometry.Topology.Simplex.NormedBall

/-! The ordinary charts used by the original literal skeleton interface are
derived from the same individual PL cells.  They are not a second geometric
input.  Only the original label occurrence and equal-rank recognition remain
as separate combinatorial obligations. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFrameGeometryFromIntrinsicCells

open R148ActualSphereCompactification R148LiteralFrameRealization
open R148AmbientCellAttachment BingLiteralPLFrameRealization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The literal Euclidean chart restricted to an actual row. -/
def physicalRowHomeomorph (k d : ℕ) (i : Row d) :
    physicalCommon k i.val ≃ₜ cell k d i where
  toFun x := ⟨⟨planeEuclideanHomeomorph.symm x.val,
    Nat.lt_succ_of_le (common_rank_le k d i x.property)⟩,x.property⟩
  invFun x := ⟨planeEuclideanHomeomorph x.val.val,by
    change i.val ⊆ name k (planeEuclideanHomeomorph.symm
      (planeEuclideanHomeomorph x.val.val))
    rw [Homeomorph.symm_apply_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (planeEuclideanHomeomorph.apply_symm_apply x.val)
  right_inv x := Subtype.ext (Subtype.ext
    (planeEuclideanHomeomorph.symm_apply_apply x.val.val))
  continuous_toFun := ((planeEuclideanHomeomorph.symm.continuous.comp
    continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (planeEuclideanHomeomorph.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

private def simplexChartHomeomorph {d : ℕ} {S : Set PhysicalSpace}
    {q : (Fin (d+1) → ℝ) → PhysicalSpace}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin (d+1))) S) :
    stdSimplex ℝ (Fin (d+1)) ≃ₜ S where
  toFun x := ⟨q x.val,hq.bijOn.mapsTo x.property⟩
  invFun y := ⟨Function.invFunOn q (stdSimplex ℝ (Fin (d+1))) y.val,
    hq.bijOn.surjOn.mapsTo_invFunOn y.property⟩
  left_inv x := Subtype.ext (hq.bijOn.invOn_invFunOn.1 x.property)
  right_inv y := Subtype.ext (hq.bijOn.invOn_invFunOn.2 y.property)
  continuous_toFun := hq.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _
  continuous_invFun := hq.isPiecewiseAffineOn_invFunOn.continuousOn.domRestrict.subtype_mk _

/-- A single certified intrinsic cell supplies exactly the old ordinary
chart and its prescribed lower-skeleton boundary equivalence. -/
theorem exists_chart_of_individual_cell (k d : ℕ) (i : Row d)
    (hc : IsPLCellOn d (physicalCommon k i.val)
      (physicalSkeleton k d ∩ physicalCommon k i.val)) :
    ∃ e : Ball (Fin d → ℝ) ≃ₜ cell k d i,
      ∀ p : Ball (Fin d → ℝ), (e p).val ∈ lower k d ↔ p.val ∈ Rim (Fin d → ℝ) := by
  obtain ⟨q,hq,hr⟩ := chart_of_euclidean_cell hc
  let b : stdSimplex ℝ (Fin (d+1)) ≃ₜ Ball (Fin d → ℝ) :=
    DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
      (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))
  let e := (b.symm.trans (simplexChartHomeomorph hq)).trans (physicalRowHomeomorph k d i)
  have q_lower (x : stdSimplex ℝ (Fin (d+1))) :
      q x.val ∈ physicalSkeleton k d ↔ x.val ∈ stdSimplexBoundary d := by
    constructor
    · intro hx
      have hb : q x.val ∈ physicalSkeleton k d ∩ physicalCommon k i.val :=
        ⟨hx,hq.bijOn.mapsTo x.property⟩
      rw [←hr] at hb
      obtain ⟨y,hy,he⟩ := hb
      exact (hq.bijOn.injOn hy.1 x.property he) ▸ hy
    · intro hx
      exact (hr.subset ⟨x.val,hx,rfl⟩).1
  have b_rim (x : stdSimplex ℝ (Fin (d+1))) :
      x.val ∈ stdSimplexBoundary d ↔ (b x).val ∈ Rim (Fin d → ℝ) := by
    have hb := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
      (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) x
    constructor
    · intro hx
      exact hb.mpr hx.2
    · intro hx
      exact ⟨x.property,hb.mp hx⟩
  refine ⟨e,fun p => ?_⟩
  change q (b.symm p).val ∈ physicalSkeleton k d ↔ p.val ∈ Rim (Fin d → ℝ)
  rw [q_lower,b_rim,b.apply_symm_apply]

/-- The ordinary FrameGeometry chart fields are actual consequences of
IndividualCells.  The two label facts below are stated literally. -/
def frameGeometry (k : ℕ)
    (occurs : ∀ x : stablePlane, ∃ z, name 3 z = name k x)
    (sameRank : ∀ d (i : Row d) (x : stablePlane),
      rank (name k x) = d → i.val ⊆ name k x → name k x = i.val)
    (cells : IndividualCells k) : FrameGeometry k where
  occurs := occurs
  sameRank := sameRank
  chart d hd i := (exists_chart_of_individual_cell k d i (cells d hd i)).choose
  chartBoundary d hd i p :=
    (exists_chart_of_individual_cell k d i (cells d hd i)).choose_spec p

end RauzyN4.BingFrameGeometryFromIntrinsicCells
