import RauzyN4.BingMovingTransverseFrame
import RauzyN4.R148StandardSphereHemispheres
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSmallSourceCollar

open BingTransverseCube (E Space cube coords)
open R148StandardSphereHemispheres (unitSphere)

set_option autoImplicit false
set_option Elab.async false

private theorem solid_in_open_neighborhood {D U : Set E} (hD : IsPLBall 3 D)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ P : Set E, IsPLBall 3 P ∧ D ⊆ interior P ∧ P ⊆ U := by
  obtain ⟨g, hg, hmodel⟩ := BingMovingTransverseFrame.solid_cube hD (by norm_num : (0 : ℝ) < 1)
  let F : Space ≃ₜ E := coords.toHomeomorph.trans g.symm
  have hunit : closedBall (0 : Space) 1 ⊆ F ⁻¹' U := by
    intro v hv
    have hv' : coords v ∈ cube 1 := ⟨v, hv, rfl⟩
    obtain ⟨z, hz, eq⟩ := hmodel.symm.subset hv'
    change g.symm (coords v) ∈ U
    rw [← eq, g.symm_apply_apply]
    exact hDU hz
  obtain ⟨δ, hδ, hbuffer⟩ := (isCompact_closedBall (0 : Space) 1).exists_cthickening_subset_open
    (hU.preimage F.continuous) hunit
  rw [cthickening_closedBall hδ.le (by norm_num : (0 : ℝ) ≤ 1) (0 : Space)] at hbuffer
  have hr : (1 : ℝ) < δ + 1 := by linarith
  have hi : (interior (cube (δ + 1))).Nonempty :=
    ⟨0, BingTransverseCube.zero_mem_interior ((zero_lt_one' ℝ).trans hr)⟩
  have hcube : IsPLBall 3 (cube (δ + 1)) := by
    simpa only [finrank_euclideanSpace_fin] using (BingTransverseCube.poly (δ + 1)).isPLBall hi
  have hgs : IsPLHomeomorphOn g.symm univ univ := hg.homeomorph_symm
  refine ⟨g.symm '' cube (δ + 1), hcube.of_isPLHomeomorphOn
    (hgs.restrict hcube.isPolyhedron (subset_univ _)), ?_, ?_⟩
  · rw [← g.symm.image_interior]
    intro z hz
    exact ⟨g z, BingTransverseCube.nest hr (hmodel.subset ⟨z, hz, rfl⟩), g.symm_apply_apply z⟩
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hy
    exact hbuffer hv

/-- Enlarge the actual source solid within its working window. Every point
of the resulting closed outer collar satisfies the prescribed root radial bound. -/
theorem small_source_collar {D Ok : Set E} (hD : IsPLBall 3 D) (inside : D ⊆ interior Ok)
    (H : E ≃ₜ E) (hH : H '' unitSphere = frontier D) {Ebudget : ℝ} (hbudget : 0 < Ebudget) :
    ∃ P : Set E, IsPLBall 3 P ∧ D ⊆ interior P ∧ P ⊆ interior Ok ∧
      ∀ z ∈ P \ interior D, |‖H.symm z‖ - 1| < Ebudget := by
  let U : Set E := {z | |‖H.symm z‖ - 1| < Ebudget}
  have hU : IsOpen U := isOpen_lt (H.symm.continuous.norm.sub continuous_const).abs continuous_const
  have hfront : frontier D ⊆ U := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hH.symm.subset hz
    have hxnorm : ‖x‖ = (1 : ℝ) := mem_sphere_zero_iff_norm.mp hx
    change |‖H.symm (H x)‖ - 1| < Ebudget
    rwa [H.symm_apply_apply, hxnorm, sub_self, abs_zero]
  have hin : D ⊆ interior D ∪ U := by
    intro z hz
    by_cases hi : z ∈ interior D
    · exact Or.inl hi
    · exact Or.inr (hfront ⟨subset_closure hz, hi⟩)
  obtain ⟨P, hP, hnest, hsafe⟩ := solid_in_open_neighborhood hD
    (isOpen_interior.inter (isOpen_interior.union hU)) (subset_inter inside hin)
  refine ⟨P, hP, hnest, hsafe.trans inter_subset_left, ?_⟩
  intro z hz
  exact (hsafe hz.1).2.resolve_left hz.2

/-- A nonempty compact set inside a working PL ball fits in the interior
of a smaller PL ball within the same window. -/
theorem inner_work_ball {K W : Set E} (hW : IsPLBall 3 W) (hK : IsCompact K)
    (kne : K.Nonempty) (inside : K ⊆ interior W) :
    ∃ Q : Set E, IsPLBall 3 Q ∧ K ⊆ interior Q ∧ Q ⊆ interior W := by
  obtain ⟨g, hg, hmodel⟩ := BingMovingTransverseFrame.solid_cube hW (by norm_num : (0 : ℝ) < 2)
  have hWin : g '' interior W = interior (cube 2) := by rw [g.image_interior, hmodel]
  let F : E → ℝ := fun x => ‖coords.symm (g x)‖
  have hF : Continuous F := (coords.symm.continuous.comp g.continuous).norm
  obtain ⟨z, hz, hzmax⟩ := hK.exists_isMaxOn kne hF.continuousOn
  have hgz : g z ∈ interior (cube 2) := hWin.subset ⟨z, inside hz, rfl⟩
  have hz2 : F z < 2 := by
    apply (BingTransverseCube.coords_mem_interior_iff (v := coords.symm (g z))).mp
    simpa only [coords.apply_symm_apply] using hgz
  obtain ⟨r, hzr, hr2⟩ := exists_between hz2
  have hr : 0 < r := (norm_nonneg (coords.symm (g z))).trans_lt hzr
  have hi : (interior (cube r)).Nonempty := ⟨0, BingTransverseCube.zero_mem_interior hr⟩
  have hcube : IsPLBall 3 (cube r) := by
    simpa only [finrank_euclideanSpace_fin] using (BingTransverseCube.poly r).isPLBall hi
  have hgs : IsPLHomeomorphOn g.symm univ univ := hg.homeomorph_symm
  refine ⟨g.symm '' cube r, hcube.of_isPLHomeomorphOn
    (hgs.restrict hcube.isPolyhedron (subset_univ _)), ?_, ?_⟩
  · rw [← g.symm.image_interior]
    intro x hx
    have hxle : F x ≤ F z := isMaxOn_iff.mp hzmax x hx
    have hxmodel : coords (coords.symm (g x)) ∈ interior (cube r) :=
      BingTransverseCube.coords_mem_interior_iff.mpr (hxle.trans_lt hzr)
    exact ⟨g x, by simpa only [coords.apply_symm_apply] using hxmodel, g.symm_apply_apply x⟩
  · rintro y ⟨v, hv, rfl⟩
    have hv' : v ∈ interior (cube 2) := BingTransverseCube.nest hr2 hv
    obtain ⟨x, hx, eq⟩ := hWin.symm.subset hv'
    rwa [← eq, g.symm_apply_apply]

end RauzyN4.BingSmallSourceCollar
