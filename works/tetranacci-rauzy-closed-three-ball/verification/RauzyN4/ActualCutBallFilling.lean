import RauzyN4.RelativeAnnulusCutCore
import RauzyN4.ActualSlabBallSupport

/-!
Sphere fillings survive an actual annular cut.  The whole actual
neighborhood is a connected obstacle with an original boundary
anchor.  A sphere in the interior of the literal remainder misses
that obstacle, so its actual filling ball misses it too and lies in
the interior of the same remainder.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCutBallFilling

open OriginalPLSurfaceCore SphericalCoreDomains

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : DecidableEq R3Coordinates := Classical.decEq _

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

theorem interior_remainder_disjoint
    {X : Type*} [TopologicalSpace X] {A W R : Set X}
    (hWreg : closure (interior W) = W) (hR : R = closure (A \ W)) :
    Disjoint (interior R) W := by
  have havoid : R ⊆ (interior W)ᶜ := by
    rw [hR]
    apply closure_minimal
    · exact fun x hx hxW => hx.2 (interior_subset hxW)
    · exact isOpen_interior.isClosed_compl
  apply disjoint_left.mpr
  intro x hxR hxW
  have hxcl : x ∈ closure (interior W) := hWreg.symm.subset hxW
  obtain ⟨y, hyR, hyW⟩ := mem_closure_iff.mp hxcl (interior R) isOpen_interior hxR
  exact havoid (interior_subset hyR) hyW

/-- The input is the actual ball-filling property of the old carrier.
Connectedness and the original boundary anchor force every new filling
ball to stay outside the removed neighborhood. -/
theorem filling_after_cut
    {A W R : Set R3Coordinates}
    (hfill : ∀ S : Set R3Coordinates, IsPLSphere 2 S → S ⊆ interior A →
      ∃ B : Set R3Coordinates, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior A)
    (hWclosed : IsClosed W) (hWreg : closure (interior W) = W)
    (hWconn : IsConnected W) (hanchor : ∃ x ∈ W, x ∉ interior A)
    (hR : R = closure (A \ W)) (hRA : R ⊆ A) :
    ∀ S : Set R3Coordinates, IsPLSphere 2 S → S ⊆ interior R →
      ∃ B : Set R3Coordinates, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior R := by
  intro S hS hSR
  have hSA : S ⊆ interior A := hSR.trans (interior_mono hRA)
  obtain ⟨B, hB, hfront, hBA⟩ := hfill S hS hSA
  have hSW : Disjoint S W := (interior_remainder_disjoint hWreg hR).mono_left hSR
  have hBW : Disjoint B W := ActualSlabBallSupport.ball_disjoint_of_connected_anchor
    hB hfront hBA hWconn hSW.symm hanchor
  have hUsub : interior A \ W ⊆ R := by
    intro x hx
    exact hR.symm.subset (subset_closure ⟨interior_subset hx.1, hx.2⟩)
  have hUint : interior A \ W ⊆ interior R :=
    interior_maximal hUsub (isOpen_interior.sdiff hWclosed)
  exact ⟨B, hB, hfront, fun x hx =>
    hUint ⟨hBA hx, fun hxW => disjoint_left.mp hBW hx hxW⟩⟩

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

/-- The entire obstacle data are produced from the actual proper
annulus and its internally constructed cut neighborhood. -/
theorem actual_annular_cut_preserves_fillings
    (N : Geometry.SimplicialComplex ℝ R3Coordinates) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hfill : ∀ S : Set R3Coordinates, IsPLSphere 2 S → S ⊆ interior N.space →
      ∃ B : Set R3Coordinates, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior N.space)
    (f : (Fin 3 → ℝ) × ℝ → R3Coordinates)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    {U : Set R3Coordinates} (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U) :
    ∀ S : Set R3Coordinates, IsPLSphere 2 S → S ⊆ interior C.remainder.space →
      ∃ B : Set R3Coordinates, IsPLBall 3 B ∧ frontier B = S ∧
        B ⊆ interior C.remainder.space := by
  letI : Finite C.refined.faces := C.finite_refined.to_subtype
  letI : Finite C.core.faces := C.finite_core.to_subtype
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  have hWclosed : IsClosed C.neighborhood.space := (isPolyhedron_space C.neighborhood).isClosed
  have hWreg : closure (interior C.neighborhood.space) = C.neighborhood.space :=
    le_antisymm ((closure_mono interior_subset).trans hWclosed.closure_subset)
      (C.neighborhood_manifold.subset_closure_interior_space (by simp [R3Coordinates]))
  have hCircle : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hPconn : IsConnected C.core.space := by
    rw [C.core_space]
    exact (hCircle.isConnected.prod (isConnected_Icc zero_le_one)).image f
      hf.isPiecewiseAffineOn.continuousOn
  have hWconn : IsConnected C.neighborhood.space := by
    rw [C.neighborhood_eq]
    exact isConnected_derivedNeighborhood_space C.core_faces hPconn
  obtain ⟨z, hz⟩ := hCircle.isConnected.nonempty
  have hp : (z, (0 : ℝ)) ∈ Cylinder := ⟨hz, le_rfl, zero_le_one⟩
  have hfrontN : frontier N.space = (boundaryComplex 3 N).space := by
    simpa only [boundaryComplex_eq_canonical] using
      (frontier_space_eq_boundaryComplex_space_of_finrank (by simp [R3Coordinates]) N hN)
  have hanchor : ∃ x ∈ C.neighborhood.space, x ∉ interior N.space := by
    refine ⟨f (z, 0), C.core_subset (mem_image_of_mem f hp), ?_⟩
    exact (hfrontN.symm.subset ((hproper (z, 0) hp).mpr (Or.inl rfl))).2
  exact filling_after_cut hfill hWclosed hWreg hWconn hanchor
    C.remainder_space C.remainder_subset

/-- The retained chartwise sphere-filling hypothesis supplies the
initial actual ball fillings, without any irreducibility oracle. -/
theorem actual_annular_cut_fillings_of_chart_filling
    (N : Geometry.SimplicialComplex ℝ R3Coordinates) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) {p : SphereThree}
    (hfill : RetainedChartFillings.ChartSphereFilling p N.space)
    (f : (Fin 3 → ℝ) × ℝ → R3Coordinates)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ q ∈ Cylinder,
      f q ∈ (boundaryComplex 3 N).space ↔ q.2 = 0 ∨ q.2 = 1)
    {U : Set R3Coordinates} (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U) :
    ∀ S : Set R3Coordinates, IsPLSphere 2 S → S ⊆ interior C.remainder.space →
      ∃ B : Set R3Coordinates, IsPLBall 3 B ∧ frontier B = S ∧
        B ⊆ interior C.remainder.space :=
  actual_annular_cut_preserves_fillings N hN
    (fun _ hS hSA => ActualSlabBallSupport.coordinate_ball_of_chartSphereFilling hfill hS hSA)
    f hf hproper C

end RauzyN4.ActualCutBallFilling
