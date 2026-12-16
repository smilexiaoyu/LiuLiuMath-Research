import RauzyN4.FrozenBoundaryCompactSupportGoal

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalBoundaryCompactSupport
open R148ActualEuclideanBoundarySphere OriginalBoundaryPuncturedCoordinates BoundaryCompactSupportGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def planeToBoundary (p : euclideanBoundary) : C(Plane2, euclideanBoundary) :=
  ⟨fun z => ((puncturedBoundaryPlane p).symm z).val,
    continuous_subtype_val.comp (puncturedBoundaryPlane p).symm.continuous⟩

theorem planeToBoundary_openEmbedding (p : euclideanBoundary) :
    IsOpenEmbedding (planeToBoundary p) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    (puncturedBoundaryPlane p).symm.isOpenEmbedding

def planeBallHomeomorph (z : Plane2) (R : ℝ) (hR : 0 < R) :
    Plane2 ≃ₜ Metric.ball z R :=
  (Homeomorph.Set.univ _).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source z R).symm).trans
      ((OpenPartialHomeomorph.univBall z R).toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target z hR))))

theorem original_open_disk_window (p : euclideanBoundary) (s : ℝ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∃ D : Set euclideanBoundary,
      IsOpen D ∧ window p r ⊆ D ∧ D ⊆ window p s ∧ Nonempty (Plane2 ≃ₜ D) := by
  let q : euclideanBoundary := ((puncturedBoundaryPlane p).symm 0).val
  have hpq : p ≠ q := fun h => ((puncturedBoundaryPlane p).symm 0).property h.symm
  let y : ({q}ᶜ : Set euclideanBoundary) := ⟨p,hpq⟩
  let z : Plane2 := puncturedBoundaryPlane q y
  let F := planeToBoundary q
  have hFz : F z = p := by
    change ((puncturedBoundaryPlane q).symm (puncturedBoundaryPlane q y)).val = p
    rw [Homeomorph.symm_apply_apply]
  let V : Set Plane2 := F ⁻¹' window p s
  have hV : IsOpen V := (window_open p s).preimage F.continuous
  have hzV : z ∈ V := by
    change F z ∈ window p s
    rw [hFz]
    exact Metric.mem_ball_self hs
  obtain ⟨R,hR,hRV⟩ := Metric.isOpen_iff.mp hV z hzV
  let D : Set euclideanBoundary := Set.image F (Metric.ball z R)
  have hD : IsOpen D := (planeToBoundary_openEmbedding q).isOpenMap _ Metric.isOpen_ball
  have hpD : p ∈ D := ⟨z,Metric.mem_ball_self hR,hFz⟩
  obtain ⟨t,ht,htD⟩ := Metric.isOpen_iff.mp hD p hpD
  let r := min t s
  have hrd : window p r ⊆ D := by
    intro x hx
    apply htD
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_left t s))
  have hds : D ⊆ window p s := by
    rintro _ ⟨x,hx,rfl⟩
    exact hRV hx
  let e : Plane2 ≃ₜ D := (planeBallHomeomorph z R hR).trans
    ((planeToBoundary_openEmbedding q).isEmbedding.homeomorphImage (Metric.ball z R))
  exact ⟨r,lt_min ht hs,min_le_right t s,D,hD,hrd,hds,⟨e⟩⟩

/-- Extension by zero factors through the ACTUAL produced intrinsic open
disk. All coefficients are integers; this is not Q/Z-homology reasoning. -/
theorem original_compact_support : OriginalBoundaryCompactSupportGoal := by
  intro p s hs
  obtain ⟨r,hr,hrs,D,hD,hrD,hDs,⟨e⟩⟩ := original_open_disk_window p s hs
  letI : Subsingleton (integralCompactlySupportedCohomology 1 D) :=
    integralCompactlySupportedCohomology_subsingleton_of_homeomorph_of_ne_finrank e 1 (by simp)
  refine ⟨r,hr,hrs,D,hD,hrD,hDs,⟨e⟩,inferInstance,?_⟩
  have hz : extension hD hDs = 0 := by
    ext a
    rw [Subsingleton.elim a 0,map_zero]
    rfl
  calc
    extension (window_open p r) _ =
        (extension hD hDs).comp (extension (window_open p r) hrD) := by
      unfold extension
      rw [← integralCompactlySupportedCohomologyPushforward_comp]
      rfl
    _ = 0 := by rw [hz,LinearMap.zero_comp]

theorem original_frozen_goal : OriginalBoundaryCompactSupportGoal := original_compact_support

end RauzyN4.OriginalBoundaryCompactSupport
