/-
The planar_chart_rim helper below is adapted from DifferentialGeometry.
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import RauzyN4.BingFourPointCirclePort
import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
import DifferentialGeometry.Topology.PiecewiseLinear.BallMarkedExtension
import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.Prism

/-! Construct a square chart whose four corners are four prescribed distinct
points of the actual intrinsic rim. Their cyclic order is produced by a PL
circle homeomorphism, then extended across the disk. No marked-circle map or
disk extension is an input. This module does not assert that an unsplit old
edge becomes four distinct sides; the shared edge subdivision is separate. -/

noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingMarkedSquareCharts

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Any two PL circles with four distinct marks admit a PL map carrying all
four marks onto the four target marks. The permutation is chosen by the
actual cyclic order; it is not prescribed as an extra premise. -/
theorem exists_circle_map_four_marks {S : Set E} {T : Set F}
    (hS : IsPLSphere 1 S) (hT : IsPLSphere 1 T)
    (v : Fin 4 → E) (w : Fin 4 → F)
    (hv : ∀ i, v i ∈ S) (hw : ∀ i, w i ∈ T)
    (hvi : Function.Injective v) (hwi : Function.Injective w) :
    ∃ (π : Equiv.Perm (Fin 4)) (g : E → F),
      IsPLHomeomorphOn g S T ∧ ∀ i, g (v i) = w (π i) := by
  obtain ⟨A,B,α,β,hα,hβ,hα0,hα1,hβ0,hβ1,hU,hI⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS (hv 0) (hv 2)
      (hvi.ne (by decide))
  have e0 : β 0 = α 0 := hβ0.trans hα0.symm
  have e1 : β 1 = α 1 := hβ1.trans hα1.symm
  have meet : A ∩ B = {α 0, α 1} := by rw [hI,hα0,hα1]
  have half : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨π₀,g₀,hg₀,e00,e01,e02,e03⟩ :=
    BingFourPointCirclePort.exists_isPLHomeomorphOn_circle_four_points
      hα hβ e0 e1 meet half half hS hv hvi
  obtain ⟨π₁,g₁,hg₁,e10,e11,e12,e13⟩ :=
    BingFourPointCirclePort.exists_isPLHomeomorphOn_circle_four_points
      hα hβ e0 e1 meet half half hT hw hwi
  have hg₀' : IsPLHomeomorphOn g₀ S S := hU ▸ hg₀
  have hg₁' : IsPLHomeomorphOn g₁ S T := hU ▸ hg₁
  let a : Fin 4 → E := ![α 0, α (1/2), α 1, β (1/2)]
  have ha (i : Fin 4) : a i ∈ S := by
    rw [←hU]
    fin_cases i
    · exact Or.inl (hα.bijOn.mapsTo (by norm_num))
    · exact Or.inl (hα.bijOn.mapsTo (by norm_num))
    · exact Or.inl (hα.bijOn.mapsTo (by norm_num))
    · exact Or.inr (hβ.bijOn.mapsTo (by norm_num))
  have e₀ (i : Fin 4) : g₀ (a i) = v (π₀ i) := by
    fin_cases i
    · exact e00
    · exact e01
    · exact e02
    · exact e03
  have e₁ (i : Fin 4) : g₁ (a i) = w (π₁ i) := by
    fin_cases i
    · exact e10
    · exact e11
    · exact e12
    · exact e13
  refine ⟨π₀.symm.trans π₁, g₁ ∘ Function.invFunOn g₀ S,
    hg₀'.symm.trans hg₁', ?_⟩
  intro i
  have eq : g₀ (a (π₀.symm i)) = v i := by simpa using e₀ (π₀.symm i)
  change g₁ (Function.invFunOn g₀ S (v i)) = w (π₁ (π₀.symm i))
  rw [←eq,hg₀'.bijOn.invOn_invFunOn.1 (ha (π₀.symm i))]
  exact e₁ (π₀.symm i)

def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

def corner : Fin 4 → ℝ × ℝ := ![(0,0),(1,0),(1,1),(0,1)]

theorem corner_injective : Function.Injective corner := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [corner]

theorem range_corner : range corner = ({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [corner]
  · rintro ⟨h0,h1⟩
    rcases z with ⟨x,y⟩
    rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

private theorem corner_frontier (i : Fin 4) : corner i ∈ frontier square := by
  have closed : IsClosed square := isClosed_Icc.prod isClosed_Icc
  rw [frontier,closed.closure_eq]
  change corner i ∈ square \ interior square
  simp only [square,interior_prod_eq,interior_Icc]
  fin_cases i <;> norm_num [corner]

/- This is the direct linear-coordinate proof from
DifferentialGeometry/Topology/PiecewiseLinear/Section34PlanarDiskBoundary.lean.
Only the already bound BallFrontier API is imported. -/
theorem planar_chart_rim {P : Set (ℝ × ℝ)}
    {r : (Fin 3 → ℝ) → ℝ × ℝ}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) P) :
    r '' stdSimplexBoundary 2 = frontier P := by
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hP : IsPolyhedron P := (show IsPLBall 2 P from ⟨r,hr⟩).isPolyhedron
  have he : IsPLHomeomorphOn e P (e '' P) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
      ((isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hP (subset_univ _)) e.injective.injOn.bijOn_image
  have h := (hr.trans he).image_stdSimplexBoundary_eq_frontier
  rw [image_comp] at h
  have hefront : e '' frontier P = frontier (e '' P) := e.toHomeomorph.image_frontier P
  rw [←hefront] at h
  exact (Set.image_injective.mpr e.injective) h

/-- Construct the square chart and all four corner assignments from an
ordinary PL disk chart and four actual distinct points on its intrinsic rim. -/
theorem exists_square_chart_with_marked_corners {D : Set E}
    {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (w : Fin 4 → E) (hw : ∀ i, w i ∈ r '' stdSimplexBoundary 2)
    (hwi : Function.Injective w) :
    ∃ (π : Equiv.Perm (Fin 4)) (q : (ℝ × ℝ) → E),
      IsPLHomeomorphOn q square D ∧
      (∀ i, q (corner i) = w (π i)) ∧
      q '' (({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ)) = range w := by
  obtain ⟨r₀,hr₀⟩ := (show IsPLBall 2 square from
    isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc zero_lt_one))
  have corners (i : Fin 4) : corner i ∈ r₀ '' stdSimplexBoundary 2 := by
    rw [planar_chart_rim hr₀]
    exact corner_frontier i
  obtain ⟨π,g,hg,values⟩ := exists_circle_map_four_marks
    hr₀.isPLSphere_image_stdSimplexBoundary hr.isPLSphere_image_stdSimplexBoundary
    corner w corners hw corner_injective hwi
  obtain ⟨q,hq,eq⟩ := exists_isPLHomeomorphOn_of_stdSimplexBoundary hr₀ hr hg
  have marked (i : Fin 4) : q (corner i) = w (π i) :=
    (eq (corners i)).trans (values i)
  refine ⟨π,q,hq,marked,?_⟩
  rw [←range_corner]
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨π i,(marked i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨corner (π.symm i),⟨π.symm i,rfl⟩,by simpa using marked (π.symm i)⟩

/-- The boundary of any square chart is the entire intrinsic rim of the
same actual PL disk; no boundary equality is an external input. -/
theorem square_chart_boundary {D : Set E} {r : (Fin 3 → ℝ) → E}
    {q : (ℝ × ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hq : IsPLHomeomorphOn q square D) :
    q '' frontier square = r '' stdSimplexBoundary 2 := by
  obtain ⟨r₀,hr₀⟩ := (show IsPLBall 2 square from
    isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc zero_lt_one))
  rw [←planar_chart_rim hr₀,image_image]
  exact (hr₀.trans hq).image_stdSimplexBoundary_congr hr

end RauzyN4.BingMarkedSquareCharts
