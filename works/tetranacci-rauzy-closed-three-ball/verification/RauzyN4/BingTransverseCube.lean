import DifferentialGeometry.Topology.PiecewiseLinear.Product
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FinCases

noncomputable section

open Set Topology Metric
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingTransverseCube

set_option autoImplicit false
set_option Elab.async false

abbrev Space := (ℝ × ℝ) × ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)

private def coordsLinear : Space ≃ₗ[ℝ] E where
  toFun v := WithLp.toLp 2 ![v.1.1, v.1.2, v.2]
  invFun w := ((w 0, w 1), w 2)
  left_inv := by
    rintro ⟨⟨x, y⟩, z⟩
    simp
  right_inv := by
    intro w
    ext i
    fin_cases i <;> simp
  map_add' := by
    intro v w
    ext i
    fin_cases i <;> simp
  map_smul' := by
    intro a v
    ext i
    fin_cases i <;> simp

/-- The two horizontal coordinates precede the height in the Euclidean model. -/
def coords : Space ≃L[ℝ] E := coordsLinear.toContinuousLinearEquiv

theorem coords_apply (v : Space) : coords v = WithLp.toLp 2 ![v.1.1, v.1.2, v.2] := rfl

theorem coords_pl : IsPLHomeomorphOn coords univ univ := by
  let A := coordsLinear.toAffineEquiv
  change IsPLHomeomorphOn A univ univ
  refine ⟨bijOn_univ.mpr A.bijective, isPiecewiseAffineOn_of_affine A.toAffineMap isOpen_univ,
    (isPiecewiseAffineOn_of_affine A.symm.toAffineMap isOpen_univ).congr fun y _ => ?_⟩
  have h : ∃ x ∈ (univ : Set Space), A x = y := ⟨A.symm y, mem_univ _, A.apply_symm_apply y⟩
  apply A.injective
  rw [Function.invFunOn_eq h]
  exact (A.apply_symm_apply y).symm

def cube (R : ℝ) : Set E := coords '' closedBall (0 : Space) R

private theorem closedBall_eq_box (R : ℝ) :
    closedBall (0 : Space) R = (Icc (-R) R ×ˢ Icc (-R) R) ×ˢ Icc (-R) R := by
  ext v
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le,
    mem_prod, mem_Icc]

private theorem interval_poly (R : ℝ) : IsHPolytope (Icc (-R) R) := by
  refine ⟨isCompact_Icc, Bool, inferInstance,
    fun b => if b then LinearMap.id else -LinearMap.id, fun _ => R, ?_⟩
  ext x
  constructor
  · intro hx b
    cases b
    · simpa using neg_le_neg hx.1
    · simpa using hx.2
  · intro hx
    have hneg : -x ≤ R := by simpa using hx false
    exact ⟨by linarith, by simpa using hx true⟩

theorem poly (R : ℝ) : IsHPolytope (cube R) := by
  rw [cube, closedBall_eq_box]
  exact (((interval_poly R).prod (interval_poly R)).prod (interval_poly R)).image_affineEquiv
    coordsLinear.toAffineEquiv

theorem interior_eq_image_ball (R : ℝ) : interior (cube R) = coords '' ball (0 : Space) R := by
  change interior (coords.toHomeomorph '' closedBall (0 : Space) R) =
    coords.toHomeomorph '' ball (0 : Space) R
  rw [← coords.toHomeomorph.image_interior, interior_closedBall']

theorem frontier_eq_image_sphere (R : ℝ) : frontier (cube R) = coords '' sphere (0 : Space) R := by
  change frontier (coords.toHomeomorph '' closedBall (0 : Space) R) =
    coords.toHomeomorph '' sphere (0 : Space) R
  rw [← coords.toHomeomorph.image_frontier, frontier_closedBall']

theorem coords_mem_cube_iff {R : ℝ} {v : Space} : coords v ∈ cube R ↔ ‖v‖ ≤ R := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact mem_closedBall_zero_iff.mp (coords.injective he ▸ hw)
  · intro hv
    exact ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩

theorem coords_mem_interior_iff {R : ℝ} {v : Space} :
    coords v ∈ interior (cube R) ↔ ‖v‖ < R := by
  rw [interior_eq_image_ball]
  constructor
  · rintro ⟨w, hw, he⟩
    exact mem_ball_zero_iff.mp (coords.injective he ▸ hw)
  · intro hv
    exact ⟨v, mem_ball_zero_iff.mpr hv, rfl⟩

theorem zero_mem_interior {R : ℝ} (hR : 0 < R) : (0 : E) ∈ interior (cube R) := by
  rw [interior_eq_image_ball]
  exact ⟨0, mem_ball_self hR, coords.map_zero⟩

theorem nest {r R : ℝ} (h : r < R) : cube r ⊆ interior (cube R) := by
  rw [interior_eq_image_ball]
  exact image_mono (closedBall_subset_ball h)

theorem compact_enclosure {K : Set E} (hK : IsCompact K) :
    ∃ R > 0, K ⊆ interior (cube R) := by
  obtain ⟨R, hR, hball⟩ := (hK.image coords.symm.continuous).isBounded.subset_ball_lt 0 (0 : Space)
  refine ⟨R, hR, ?_⟩
  intro p hp
  rw [interior_eq_image_ball]
  exact ⟨coords.symm p, hball ⟨p, hp, rfl⟩, coords.apply_symm_apply p⟩

theorem shrink_inside {R : ℝ} (_hR : 0 < R) {p : E} (hp : p ∈ interior (cube R)) :
    ∃ r < R, 0 < r ∧ p ∈ interior (cube r) := by
  rw [interior_eq_image_ball] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨r, hvr, hrR⟩ := exists_between (mem_ball_zero_iff.mp hv)
  refine ⟨r, hrR, (norm_nonneg v).trans_lt hvr, ?_⟩
  rw [interior_eq_image_ball]
  exact ⟨v, mem_ball_zero_iff.mpr hvr, rfl⟩

theorem coords_mem_frontier_iff {R : ℝ} {v : Space} :
    coords v ∈ frontier (cube R) ↔ ‖v‖ = R := by
  rw [frontier_eq_image_sphere]
  constructor
  · rintro ⟨w, hw, he⟩
    exact mem_sphere_zero_iff_norm.mp (coords.injective he ▸ hw)
  · intro hv
    exact ⟨v, mem_sphere_zero_iff_norm.mpr hv, rfl⟩

theorem exists_mem_frontier_intermediate {p : E} (hp : p ∈ interior (cube 2) \ cube 1) :
    ∃ t ∈ Ioo (1 : ℝ) 2, p ∈ frontier (cube t) := by
  obtain ⟨v, rfl⟩ := coords.surjective p
  refine ⟨‖v‖, ⟨?_, coords_mem_interior_iff.mp hp.1⟩, coords_mem_frontier_iff.mpr rfl⟩
  exact lt_of_not_ge fun h => hp.2 (coords_mem_cube_iff.mpr h)

/-- Over a strict horizontal sub-square and at positive height, only the upper face occurs. -/
theorem frontier_iff_height {R : ℝ} {v : Space} (hbase : ‖v.1‖ < R) (hz : 0 < v.2) :
    coords v ∈ frontier (cube R) ↔ v.2 = R := by
  rw [coords_mem_frontier_iff, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hz]
  by_cases h : ‖v.1‖ ≤ v.2
  · rw [max_eq_right h]
  · have h' : v.2 ≤ ‖v.1‖ := (lt_of_not_ge h).le
    rw [max_eq_left h']
    exact iff_of_false hbase.ne (h'.trans_lt hbase).ne

theorem frontier_iff_height_of_mem_closedBall {r R : ℝ} {v : Space} (hrR : r < R)
    (hbase : v.1 ∈ closedBall (0 : ℝ × ℝ) r) (hz : 0 < v.2) :
    coords v ∈ frontier (cube R) ↔ v.2 = R :=
  frontier_iff_height ((mem_closedBall_zero_iff.mp hbase).trans_lt hrR) hz

def top (R : ℝ) : E := coords ((0, 0), R)

theorem continuous_top : Continuous top := by
  have hline : Continuous (fun z : ℝ => ((0 : ℝ × ℝ), z)) := continuous_const.prodMk continuous_id
  exact coords.continuous.comp hline

theorem top_mem_frontier {R : ℝ} (hR : 0 < R) : top R ∈ frontier (cube R) := by
  have hbase : ‖(0 : ℝ × ℝ)‖ < R := by simpa using hR
  exact (frontier_iff_height (v := (0, R)) hbase hR).mpr rfl

def tube (r : ℝ) : Set Space := closedBall (0 : ℝ × ℝ) r ×ˢ Icc (1 - r) (2 + r)

def level (z : ℝ) : Set Space := {v | v.2 = z}

theorem tube_frontier {r R : ℝ} (hrR : r < R) (hr1 : r < 1) :
    tube r ∩ coords ⁻¹' frontier (cube R) = tube r ∩ level R := by
  ext v
  change (v ∈ tube r ∧ coords v ∈ frontier (cube R)) ↔ (v ∈ tube r ∧ v.2 = R)
  refine and_congr_right fun hv => ?_
  have hbase : v.1 ∈ closedBall (0 : ℝ × ℝ) r := hv.1
  have hz : (1 - r : ℝ) ≤ v.2 := hv.2.1
  exact frontier_iff_height_of_mem_closedBall hrR hbase (by linarith)

theorem tube_frontier_one {r : ℝ} (_hr : 0 < r) (hr' : r < 1 / 4) :
    tube r ∩ coords ⁻¹' frontier (cube 1) = tube r ∩ level 1 :=
  tube_frontier (by linarith) (by linarith)

theorem tube_frontier_two {r : ℝ} (_hr : 0 < r) (hr' : r < 1 / 4) :
    tube r ∩ coords ⁻¹' frontier (cube 2) = tube r ∩ level 2 :=
  tube_frontier (by linarith) (by linarith)

theorem tube_inter_level {r z : ℝ} (hz : z ∈ Icc (1 - r) (2 + r)) :
    tube r ∩ level z = closedBall (0 : ℝ × ℝ) r ×ˢ {z} := by
  ext v
  change ((v.1 ∈ closedBall (0 : ℝ × ℝ) r ∧ v.2 ∈ Icc (1 - r) (2 + r)) ∧ v.2 = z) ↔
    v.1 ∈ closedBall (0 : ℝ × ℝ) r ∧ v.2 = z
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hz⟩, h.2⟩⟩

theorem tube_frontier_one_eq_prod {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    tube r ∩ coords ⁻¹' frontier (cube 1) = closedBall (0 : ℝ × ℝ) r ×ˢ {1} := by
  have h : (1 : ℝ) ∈ Icc (1 - r) (2 + r) := ⟨by linarith, by linarith⟩
  rw [tube_frontier_one hr hr', tube_inter_level h]

theorem tube_frontier_two_eq_prod {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    tube r ∩ coords ⁻¹' frontier (cube 2) = closedBall (0 : ℝ × ℝ) r ×ˢ {2} := by
  have h : (2 : ℝ) ∈ Icc (1 - r) (2 + r) := ⟨by linarith, by linarith⟩
  rw [tube_frontier_two hr hr', tube_inter_level h]

end RauzyN4.BingTransverseCube
