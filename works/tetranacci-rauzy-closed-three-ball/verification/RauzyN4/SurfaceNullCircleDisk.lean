import RauzyN4.SurfaceBoundaryInjection
import RauzyN4.SurfaceSeparatingInjection

/-!
An actual simple interior circle in a connected orientable finite PL
surface bounds an actual embedded PL disk whenever its fundamental-group
inclusion has a kernel.  The proof constructs the nonseparating cut or
the two separating sides internally.  The resulting disk has the same
literal circle as boundary and avoids the original surface boundary.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceNullCircleDisk

open SurfaceBoundaryCircleInjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem parameter_of_disk_side
    (K M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    {J : Set E} (hJ : IsPLSphere 1 J)
    (hBd : Disjoint J (boundaryComplex 2 K).space)
    (hMK : M.space ⊆ K.space)
    (hMbd : (boundaryComplex 2 M).space = J ∪ (M.space ∩ (boundaryComplex 2 K).space))
    (hball : IsPLBall 2 M.space) :
    ∃ r : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) M.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint M.space (boundaryComplex 2 K).space := by
  have hJbd : J ⊆ (boundaryComplex 2 M).space := subset_union_left.trans hMbd.symm.subset
  have hboundary : (boundaryComplex 2 M).space = J :=
    (eq_of_subset_of_isPLSphere_one hJ (isPLSphere_boundaryComplex_space_of_isPLBall M hball) hJbd).symm
  obtain ⟨r, hr⟩ := id hball
  refine ⟨r, hr, (hr.image_stdSimplexBoundary_eq_boundaryComplex M rfl).trans hboundary, ?_⟩
  apply disjoint_left.mpr
  intro x hxM hxB
  have hxJ : x ∈ J := hboundary.subset (hMbd.symm.subset (Or.inr ⟨hxM, hxB⟩))
  exact disjoint_left.mp hBd hxJ hxB

/-- A failure of injection produces the actual disk and its actual
boundary parameter.  No abstract disk recognition or surface-group
classification principle is assumed. -/
theorem exists_disk_of_inclusion_not_injective
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space) (x : J)
    (hfail : ¬ Function.Injective (FundamentalGroup.map (circleInclusion K hJK) x)) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint D (boundaryComplex 2 K).space := by
  have hsep : ¬ IsPreconnected (K.space \ J) := by
    intro hnonsep
    obtain ⟨T⟩ := SurfaceNonseparatingCut.exists_actual_cut K hK hor hJ hJK hBd hnonsep
    exact hfail (T.core_injective x)
  obtain ⟨T⟩ := SurfaceSeparatingInjection.exists_actual_sides K hK hor hconn hJ hJK hBd hsep
  letI : Finite T.left.faces := T.finite_left.to_subtype
  letI : Finite T.right.faces := T.finite_right.to_subtype
  have hLJ : J ⊆ (boundaryComplex 2 T.left).space :=
    subset_union_left.trans T.left_boundary.symm.subset
  have hRJ : J ⊆ (boundaryComplex 2 T.right).space :=
    subset_union_left.trans T.right_boundary.symm.subset
  have hsome : IsPLBall 2 T.left.space ∨ IsPLBall 2 T.right.space := by
    by_contra hnot
    have hLnot : ¬ IsPLBall 2 T.left.space := fun h => hnot (Or.inl h)
    have hRnot : ¬ IsPLBall 2 T.right.space := fun h => hnot (Or.inr h)
    have hL := SurfaceBoundaryInjection.circle_inclusion_injective_unless_disk
      T.left T.left_manifold T.left_orientable T.left_connected hJ hLJ hLnot x
    have hR := SurfaceBoundaryInjection.circle_inclusion_injective_unless_disk
      T.right T.right_manifold T.right_orientable T.right_connected hJ hRJ hRnot x
    exact hfail (T.seam_injective x hL hR)
  rcases hsome with hL | hR
  · obtain ⟨r, hr, hrJ, hdisj⟩ := parameter_of_disk_side K T.left hJ hBd
      T.left_subset T.left_boundary hL
    exact ⟨T.left.space, r, hr, T.left_subset, hrJ, hdisj⟩
  · obtain ⟨r, hr, hrJ, hdisj⟩ := parameter_of_disk_side K T.right hJ hBd
      T.right_subset T.right_boundary hR
    exact ⟨T.right.space, r, hr, T.right_subset, hrJ, hdisj⟩

/-- One actual nontrivial loop in the circle which becomes null in the
surface suffices.  Its kernel witness is passed to the actual cut proof. -/
theorem exists_disk_of_nontrivial_loop_null_in_surface
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space)
    {x : J} (p : Path x x) (hp : ¬ p.Homotopic (Path.refl x))
    (hnull : (p.map (continuous_inclusion hJK)).Homotopic (Path.refl (Set.inclusion hJK x))) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint D (boundaryComplex 2 K).space := by
  apply exists_disk_of_inclusion_not_injective K hK hor hconn hJ hJK hBd x
  intro hi
  apply hp
  apply Path.Homotopic.Quotient.eq.mp
  apply hi
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hJK)) =
    Path.Homotopic.Quotient.refl (Set.inclusion hJK x)
  exact Path.Homotopic.Quotient.eq.mpr hnull

/-- Every specified basepoint of an actual PL circle has an actual
nontrivial loop; this supplies disk-base and null-circle consumers. -/
theorem exists_nontrivial_loop_of_circle {J : Set E} (hJ : IsPLSphere 1 J) (y : J) :
    ∃ p : Path y y, ¬ p.Homotopic (Path.refl y) := by
  obtain ⟨L, hLfin, hLspace⟩ := hJ.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  have hdim : Module.finrank ℚ ((fieldSingularChains (k := ℚ) (X := J)).homology 1) = 1 := by
    rw [← hLspace]
    exact bettiOne_polygon L (hLspace.symm ▸ hJ)
  letI : Nontrivial ((fieldSingularChains (k := ℚ) (X := J)).homology 1) :=
    Module.nontrivial_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  letI : PathConnectedSpace J := isPathConnected_iff_pathConnectedSpace.mp hJ.isPathConnected_one
  obtain ⟨p, hp⟩ := AnnularHomologicalWalkTransport.exists_nonzero_loop_of_nontrivial_homology
    (k := ℚ) y
  refine ⟨p, ?_⟩
  intro hh
  apply hp
  apply (AnnularHomologicalGraphCycle.pathClass_eq_zero_iff p).mp
  exact (AnnularHomologicalGraphCycle.pathClass_homotopic hh).trans
    (AnnularHomologicalGraphCycle.pathClass_refl y)

/-- The null-circle form used to eliminate actual intersection circles:
all circle loops become null in the surface.  A nontrivial actual circle
loop is produced internally from its one-dimensional rational homology. -/
theorem exists_disk_of_circle_loops_null
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space)
    (hnull : ∀ (x : J) (p : Path x x),
      (p.map (continuous_inclusion hJK)).Homotopic (Path.refl (Set.inclusion hJK x))) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint D (boundaryComplex 2 K).space := by
  obtain ⟨x, hx⟩ := hJ.nonempty
  let y : J := ⟨x, hx⟩
  obtain ⟨p, hp⟩ := exists_nontrivial_loop_of_circle hJ y
  exact exists_disk_of_nontrivial_loop_null_in_surface
    K hK hor hconn hJ hJK hBd p hp (hnull y p)

end RauzyN4.SurfaceNullCircleDisk
