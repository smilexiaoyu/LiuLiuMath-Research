import RauzyN4.WalledAnnularCutGeometry
import RauzyN4.ActualCutBallFilling

/-!
Actual sphere fillings in the same quarter-band remainder.  The
connected removed band has a point on the original boundary.  The
original filling ball of any sphere in the new interior therefore
misses the entire band and lies in the new interior.  No new filling
or irreducibility assumption is introduced.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledAnnularCutFillings

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

abbrev E3 := WalledSurfaceCobordism.E3
local instance : DecidableEq E3 := Classical.decEq _

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

/-- The connected-obstacle argument depends only on the actual
frontier and the original boundary anchor, so it also applies in the
Euclidean coordinates of the walled hierarchy. -/
theorem ball_disjoint_of_connected_anchor
    {A B F S : Set E3} (hB : IsPLBall 3 B) (hfront : frontier B = S)
    (hBin : B ⊆ interior A) (hF : IsConnected F) (hFS : Disjoint F S)
    (hanchor : ∃ x ∈ F, x ∉ interior A) : Disjoint B F := by
  have hcover : F ⊆ interior B ∪ Bᶜ := by
    intro x hx
    by_cases hxB : x ∈ B
    · left
      by_contra hn
      exact disjoint_left.mp hFS hx (hfront.subset ⟨subset_closure hxB, hn⟩)
    · exact Or.inr hxB
  have hdis : Disjoint (interior B) Bᶜ :=
    disjoint_left.mpr (fun _ hx hxc => hxc (interior_subset hx))
  rcases hF.isPreconnected.subset_or_subset isOpen_interior
      hB.isPolyhedron.isClosed.isOpen_compl hdis hcover with hin | hout
  · obtain ⟨x, hxF, hxA⟩ := hanchor
    exact (hxA (hBin (interior_subset (hin hxF)))).elim
  · exact disjoint_left.mpr (fun _ hxB hxF => hout hxF hxB)

theorem filling_after_connected_cut
    {A W R : Set E3}
    (hfill : ∀ S : Set E3, IsPLSphere 2 S → S ⊆ interior A →
      ∃ B : Set E3, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior A)
    (hWclosed : IsClosed W) (hWreg : closure (interior W) = W)
    (hWconn : IsConnected W) (hanchor : ∃ x ∈ W, x ∉ interior A)
    (hR : R = closure (A \ W)) (hRA : R ⊆ A) :
    ∀ S : Set E3, IsPLSphere 2 S → S ⊆ interior R →
      ∃ B : Set E3, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior R := by
  intro S hS hSR
  obtain ⟨B, hB, hfront, hBA⟩ := hfill S hS (hSR.trans (interior_mono hRA))
  have hSW : Disjoint S W :=
    (ActualCutBallFilling.interior_remainder_disjoint hWreg hR).mono_left hSR
  have hBW : Disjoint B W :=
    ball_disjoint_of_connected_anchor hB hfront hBA hWconn hSW.symm hanchor
  have hUsub : interior A \ W ⊆ R := by
    intro x hx
    exact hR.symm.subset (subset_closure ⟨interior_subset hx.1, hx.2⟩)
  have hUint : interior A \ W ⊆ interior R :=
    interior_maximal hUsub (isOpen_interior.sdiff hWclosed)
  exact ⟨B, hB, hfront, fun x hx =>
    hUint ⟨hBA hx, fun hxW => disjoint_left.mp hBW hx hxW⟩⟩

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

variable {D : WalledSurfaceCobordism.Data} {U : Set E3}
  {f : (Fin 3 → ℝ) × ℝ → E3}
  {C : RelativeAnnulusCutCore.Data D.carrier (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {P : ActualCenteredAnnulusProduct.Data S}

/-- The same actual quarter cut supplies the entire connected
obstacle and its boundary anchor internally. -/
theorem actual_fillings
    (G : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4)) :
    ∀ T : Set E3, IsPLSphere 2 T → T ⊆ interior G.cut.remainder.space →
      ∃ B : Set E3, IsPLBall 3 B ∧ frontier B = T ∧
        B ⊆ interior G.cut.remainder.space := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite G.cut.neighborhood.faces := G.cut.finite_neighborhood.to_subtype
  have hWclosed : IsClosed G.cut.neighborhood.space :=
    (isPolyhedron_space G.cut.neighborhood).isClosed
  have hWreg : closure (interior G.cut.neighborhood.space) = G.cut.neighborhood.space :=
    le_antisymm ((closure_mono interior_subset).trans hWclosed.closure_subset)
      (G.cut.neighborhood_manifold.subset_closure_interior_space (by simp [E3, WalledSurfaceCobordism.E3]))
  have hCircle : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hAconn : IsConnected P.surface.space := by
    rw [← P.parameter_product.image_eq]
    exact (hCircle.isConnected.prod (isConnected_Icc zero_le_one)).image P.parameter
      P.parameter_product.isPiecewiseAffineOn.continuousOn
  have hWconn : IsConnected G.cut.neighborhood.space := by
    rw [G.cut.neighborhood_space]
    exact (hAconn.prod (isConnected_Icc (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num))).image
      P.map G.cut.product_map.isPiecewiseAffineOn.continuousOn
  obtain ⟨z, hz⟩ := hCircle.nonempty
  have hp : P.parameter (z, 0) ∈ P.surface.space :=
    P.parameter_product.bijOn.mapsTo ⟨hz, by norm_num⟩
  have hpbd : P.parameter (z, 0) ∈ (boundaryComplex 2 P.surface).space :=
    P.surface_boundary.symm.subset ⟨(z, 0), ⟨hz, Or.inl rfl⟩, rfl⟩
  have hfrontN : frontier D.carrier.space = (boundaryComplex 3 D.carrier).space := by
    simpa only [boundaryComplex_eq_canonical] using
      (frontier_space_eq_boundaryComplex_space_of_finrank
        (by simp [E3, WalledSurfaceCobordism.E3]) D.carrier D.manifold)
  have hanchor : ∃ x ∈ G.cut.neighborhood.space, x ∉ interior D.carrier.space := by
    refine ⟨P.map (P.parameter (z, 0), 1 / 4), ?_, ?_⟩
    · exact G.cut.neighborhood_space.symm.subset
        ⟨(P.parameter (z, 0), 1 / 4), ⟨hp, by norm_num⟩, rfl⟩
    · exact (hfrontN.symm.subset
        ((P.original_boundary _ ⟨hp, by norm_num⟩).mpr hpbd)).2
  exact filling_after_connected_cut D.fillings hWclosed hWreg hWconn hanchor
    G.cut.remainder_space G.cut.remainder_subset

end RauzyN4.WalledAnnularCutFillings
