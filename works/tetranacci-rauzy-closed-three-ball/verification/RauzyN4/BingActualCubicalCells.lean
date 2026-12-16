import RauzyN4.R148LiteralMacroVertexOracle
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import DifferentialGeometry.Topology.PiecewiseLinear.BallGluing
import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier

/-!
Actual cubical cells for the original dual macro construction. Every facet
is built from its three free real coordinates. Its physical projection is
the literal original P followed by the literal Euclidean plane chart.
No PL-ball status is a hypothesis of the facet or one-cube macro producer.
-/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualCubicalCells

open R148SteppedSurfaceProjection R148ActualSphereCompactification

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def unitCube (ι : Type) : Set (ι → ℝ) := Icc 0 1

theorem unitCube_isHPolytope (ι : Type) [Fintype ι] :
    IsHPolytope (unitCube ι) := by
  classical
  refine ⟨isCompact_Icc, ι × Bool, inferInstance,
    (fun p => if p.2 then LinearMap.proj p.1 else -(LinearMap.proj p.1)),
    (fun p => if p.2 then 1 else 0), ?_⟩
  ext x
  change ((∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1)) ↔ _
  constructor
  · rintro ⟨h0, h1⟩ ⟨i, b⟩
    cases b
    · change -x i ≤ 0
      linarith [h0 i]
    · exact h1 i
  · intro h
    constructor
    · intro i
      have hi := h (i, false)
      change -x i ≤ 0 at hi
      linarith
    · intro i
      exact h (i, true)

theorem unitCube_isPLBall (ι : Type) [Fintype ι] :
    IsPLBall (Fintype.card ι) (unitCube ι) := by
  let c : ι → ℝ := fun _ => 1 / 2
  have hsub : ball c (1 / 4) ⊆ unitCube ι := by
    intro x hx
    have hdist : dist x c ≤ (1 / 4 : ℝ) := (mem_ball.mp hx).le
    have hcoords := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hdist
    constructor
    · intro i
      change (0 : ℝ) ≤ x i
      have hi := hcoords i
      change |x i - 1 / 2| ≤ (1 / 4 : ℝ) at hi
      have hi' := abs_le.mp hi
      linarith
    · intro i
      change x i ≤ (1 : ℝ)
      have hi := hcoords i
      change |x i - 1 / 2| ≤ (1 / 4 : ℝ) at hi
      have hi' := abs_le.mp hi
      linarith
  have hc : c ∈ interior (unitCube ι) := by
    apply interior_mono hsub
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self (by norm_num)
  simpa using (unitCube_isHPolytope ι).isPLBall ⟨c, hc⟩

abbrev FreeCoordinates (i : Fin 4) := {k : Fin 4 // k ≠ i}

def insertLinear (i : Fin 4) : (FreeCoordinates i → ℝ) →ₗ[ℝ] R4 where
  toFun u k := if h : k = i then 0 else u ⟨k, h⟩
  map_add' u v := by
    ext k
    by_cases h : k = i <;> simp [h]
  map_smul' r u := by
    ext k
    by_cases h : k = i <;> simp [h]

def facetParam (z : Z4) (i : Fin 4) : (FreeCoordinates i → ℝ) →ᵃ[ℝ] R4 :=
  AffineMap.const ℝ (FreeCoordinates i → ℝ) (latticeVec z) +
    (insertLinear i).toAffineMap

theorem facetParam_apply (z : Z4) (i : Fin 4) (u : FreeCoordinates i → ℝ) (k : Fin 4) :
    facetParam z i u k = (z k : ℝ) + if h : k = i then 0 else u ⟨k, h⟩ := rfl

theorem facetParam_injective (z : Z4) (i : Fin 4) : Function.Injective (facetParam z i) := by
  intro u v huv
  funext k
  have hk := congrFun huv k.val
  simp only [facetParam_apply, dif_neg k.property] at hk
  exact add_left_cancel hk

theorem facetParam_image (z : Z4) (i : Fin 4) :
    facetParam z i '' unitCube (FreeCoordinates i) = facet z i := by
  ext x
  constructor
  · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
    change ∀ k, (0 : ℝ) ≤ u k at h0
    change ∀ k, u k ≤ (1 : ℝ) at h1
    constructor
    · intro k
      rw [facetParam_apply]
      by_cases h : k = i
      · rw [dif_pos h, add_zero]
        constructor <;> linarith
      · rw [dif_neg h]
        constructor <;> linarith [h0 ⟨k, h⟩, h1 ⟨k, h⟩]
    · rw [facetParam_apply, dif_pos rfl, add_zero]
  · intro hx
    let u : FreeCoordinates i → ℝ := fun k => x k.val - (z k.val : ℝ)
    have hu : u ∈ unitCube (FreeCoordinates i) := by
      constructor
      · intro k
        exact sub_nonneg.mpr (hx.1 k.val).1
      · intro k
        change x k.val - (z k.val : ℝ) ≤ 1
        linarith [(hx.1 k.val).2]
    refine ⟨u, hu, ?_⟩
    funext k
    rw [facetParam_apply]
    by_cases h : k = i
    · subst k
      rw [dif_pos rfl, add_zero]
      exact hx.2.symm
    · rw [dif_neg h]
      dsimp [u]
      ring

theorem facet_isPLBall (z : Z4) (i : Fin 4) : IsPLBall 3 (facet z i) := by
  classical
  have hcard : Fintype.card (FreeCoordinates i) = 3 := by
    fin_cases i <;> decide
  have hc : IsPLBall 3 (unitCube (FreeCoordinates i)) := by
    simpa only [hcard] using unitCube_isPLBall (FreeCoordinates i)
  have hp := unitCube_isHPolytope (FreeCoordinates i)
  have hm := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope (facetParam z i) hp)
    (facetParam_injective z i).injOn.bijOn_image
  rw [facetParam_image] at hm
  exact hc.of_isPLHomeomorphOn hm

/-- The physical linear map is exactly Q after the original stable projection P. -/
def physicalProjection : R4 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun j : Fin 3 => P x j.castSucc)
  map_add' x y := by
    ext j
    change P (x + y) j.castSucc = P x j.castSucc + P y j.castSucc
    rw [P_add]
    rfl
  map_smul' r x := by
    ext j
    change P (r • x) j.castSucc = r * P x j.castSucc
    rw [P_smul]
    rfl

theorem physicalProjection_eq (x : R4) :
    physicalProjection x = planeEuclideanHomeomorph ⟨P x, total_P x⟩ := rfl

theorem physicalProjection_injOn_surface : InjOn physicalProjection surface := by
  intro x hx y hy hxy
  apply projection_injOn_surface hx hy
  have hq : planeEuclideanHomeomorph ⟨P x, total_P x⟩ =
      planeEuclideanHomeomorph ⟨P y, total_P y⟩ := hxy
  exact congrArg Subtype.val (planeEuclideanHomeomorph.injective hq)

theorem projected_facet_isPLBall (z : Z4) (i : Fin 4) (hv : ValidFacet z i) :
    IsPLBall 3 (physicalProjection '' facet z i) := by
  have hf := facet_isPLBall z i
  have hp := hf.isPolyhedron
  have hsub : facet z i ⊆ surface := by
    intro x hx
    exact ⟨z, i, hv, hx⟩
  have hinj : InjOn physicalProjection (facet z i) :=
    physicalProjection_injOn_surface.mono hsub
  have hglobal : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  have hlocal : IsPiecewiseAffineOn physicalProjection (facet z i) :=
    hglobal.mono_of_isPolyhedron hp (subset_univ _)
  exact hf.of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp hlocal hinj.bijOn_image)

/-- The literal colour-three macro at burn-in three is already one actual physical PL ball. -/
theorem macro_three_colour_three_isPLBall :
    IsPLBall 3 (physicalProjection '' generatedCarrier 3 (3 : Fin 4)) := by
  have ht : R148LiteralMacroVertexOracle.tiles ((0 : Z4), (3 : Fin 4)) 3 =
      {((![0, 1, 0, 0] : Z4), (0 : Fin 4))} := by decide
  have hfacet : generatedCarrier 3 (3 : Fin 4) = facet (![0, 1, 0, 0] : Z4) 0 := by
    rw [← R148LiteralMacroVertexOracle.macroCarrier_zero]
    ext x
    simp only [R148LiteralMacroVertexOracle.macroCarrier, ht, Finset.mem_singleton,
      mem_setOf_eq, exists_eq_left]
  rw [hfacet]
  apply projected_facet_isPLBall
  apply descendant_valid
    (s := ((0 : Z4), (3 : Fin 4)))
    (t := ((![0, 1, 0, 0] : Z4), (0 : Fin 4)))
    (n := 3) (valid_zero (3 : Fin 4))
  apply (R148LiteralMacroVertexOracle.mem_tiles_iff
    ((0 : Z4), (3 : Fin 4)) ((![0, 1, 0, 0] : Z4), (0 : Fin 4)) 3).mp
  rw [ht]
  exact Finset.mem_singleton_self _

/-- The two boundary conditions in the standard three-ball gluing theorem are automatic. -/
theorem isPLBall_union_of_disk_intersection {C D : Set E3}
    (hC : IsPLBall 3 C) (hD : IsPLBall 3 D) (hI : IsPLBall 2 (C ∩ D)) :
    IsPLBall 3 (C ∪ D) := by
  apply isPLBall_union_of_inter_isPLBall_two hC hD hI
  · exact hD.inter_subset_frontier_of_isPLBall hI (by norm_num)
  · have hI' : IsPLBall 2 (D ∩ C) := by
      rw [Set.inter_comm]
      exact hI
    have hfront : D ∩ C ⊆ frontier D :=
      hC.inter_subset_frontier_of_isPLBall hI' (by norm_num)
    intro x hx
    exact hfront ⟨hx.2, hx.1⟩

end RauzyN4.BingActualCubicalCells
