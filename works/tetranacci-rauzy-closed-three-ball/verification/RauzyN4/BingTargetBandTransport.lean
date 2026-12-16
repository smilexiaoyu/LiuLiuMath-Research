import RauzyN4.BingRegularSeamBand

noncomputable section

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.BingOriginalSphereRetraction RauzyN4.BingOriginalFineSideFaces
open RauzyN4.BingR148PullbackFaces RauzyN4.BingOriginalTargetSeam
open RauzyN4.BingRegularSeamBand

namespace RauzyN4.BingTargetBandTransport

set_option autoImplicit false

/-- The interpolated target height agrees with the original affine height on every face. -/
theorem target_simplicial_height (A : AdjacentFaces) {x : SourceSpace} (hx : x ∈ A.R.space) :
    simplicialMap A.R heightCoordinate x = heightCoordinate x := by
  obtain ⟨u,hu,hx⟩ := A.R.mem_space_iff.mp hx
  rw [simplicialMap_eq_of_mem A.R heightCoordinate hu hx]
  simpa only [map_sum, map_smul] using congrArg heightCoordinate (sum_weights_smul hx)

private theorem model_eq_fiber (A : AdjacentFaces) (t : ℝ) :
    levelModel A t = fiber A.R heightCoordinate t := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨hx,(target_simplicial_height A hx).trans he⟩
  · rintro ⟨hx,he⟩
    exact ⟨hx,(target_simplicial_height A hx).symm.trans he⟩

/-- Express the whole simplicial strip in the original sphere parameter. -/
private def stripTransport (A : AdjacentFaces) (l u : ℝ) :
    strip A.R heightCoordinate l u ≃ₜ band A l u where
  toFun x := ⟨parameter A.R A.subdivision ⟨x.val, x.property.1⟩, by
    change height A (parameter A.R A.subdivision _) ∈ Icc l u
    rw [height_parameter]
    have hh : simplicialMap A.R heightCoordinate x.val ∈ Icc l u := x.property.2
    rw [target_simplicial_height A x.property.1] at hh
    exact hh⟩
  invFun q := ⟨((parameter A.R A.subdivision).symm q.val).val,
    ⟨((parameter A.R A.subdivision).symm q.val).property, by
      change simplicialMap A.R heightCoordinate ((parameter A.R A.subdivision).symm q.val).val ∈ Icc l u
      rw [target_simplicial_height A ((parameter A.R A.subdivision).symm q.val).property]
      exact q.property⟩⟩
  left_inv x := by
    apply Subtype.ext
    change ((parameter A.R A.subdivision).symm (parameter A.R A.subdivision ⟨x.val, x.property.1⟩)).val = x.val
    rw [Homeomorph.symm_apply_apply]
  right_inv q := Subtype.ext ((parameter A.R A.subdivision).apply_symm_apply q.val)
  continuous_toFun := ((parameter A.R A.subdivision).continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    ((parameter A.R A.subdivision).symm.continuous.comp continuous_subtype_val)).subtype_mk _

/-- Product coordinates on exactly the target strip of the given seam, based at its original level. -/
def targetChart {A : AdjacentFaces} (T : Seam A) :
    (level A T.t × Icc T.l T.u) ≃ₜ band A T.l T.u := by
  let : Finite A.R.faces := A.facesFinite.to_subtype
  let k := (levelTransport A T.t).symm.trans (Homeomorph.setCongr (model_eq_fiber A T.t))
  exact ((k.prodCongr (Homeomorph.refl (Icc T.l T.u))).trans
    (BingRegularSeamBand.bandHomeomorph T.avoids ⟨T.l_lt.le, T.t_lt.le⟩).symm).trans
      (stripTransport A T.l T.u)

theorem targetChart_apply {A : AdjacentFaces} (T : Seam A)
    (z : level A T.t) (b : Icc T.l T.u) :
    ((parameter A.R A.subdivision).symm (targetChart T (z,b)).val).val =
      move A.R heightCoordinate ((parameter A.R A.subdivision).symm z.val).val T.t b.val := by
  change ((parameter A.R A.subdivision).symm (parameter A.R A.subdivision _)).val = _
  exact congrArg Subtype.val ((parameter A.R A.subdivision).symm_apply_apply _)

theorem targetChart_height {A : AdjacentFaces} (T : Seam A)
    (z : level A T.t) (b : Icc T.l T.u) :
    height A (targetChart T (z,b)).val = b.val := by
  let x := (parameter A.R A.subdivision).symm z.val
  have hz : simplicialMap A.R heightCoordinate x.val = T.t :=
    (target_simplicial_height A x.property).trans z.property
  obtain ⟨hm, he⟩ := move_height T.avoids x.property ⟨T.l_lt.le,T.t_lt.le⟩ b.property hz
  change heightCoordinate (((parameter A.R A.subdivision).symm (targetChart T (z,b)).val).val) = _
  rw [targetChart_apply]
  exact (target_simplicial_height A hm).symm.trans he

theorem targetChart_center {A : AdjacentFaces} (T : Seam A) (z : level A T.t) :
    (targetChart T (z, ⟨T.t,T.l_lt.le,T.t_lt.le⟩)).val = z.val := by
  apply (parameter A.R A.subdivision).symm.injective
  apply Subtype.ext
  rw [targetChart_apply]
  exact move_self T.avoids ((parameter A.R A.subdivision).symm z.val).property ⟨T.l_lt.le,T.t_lt.le⟩

end RauzyN4.BingTargetBandTransport
