import RauzyN4.WalledAnnularCutFillings

/-!
Sphere fillings for an actual proper-disk product cut of the same
walled carrier.  The middle disk band is internally connected and
has an original-boundary anchor.  Its literal complementary finite
complex therefore inherits the old actual ball fillings.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledDiskCutFillings

open WalledSurfaceCobordism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : DecidableEq E3 := Classical.decEq _

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

/-- The actual disk, actual product cut and original proper-boundary
criterion manufacture the connected obstacle and its boundary anchor.
The conclusion concerns the very same `R.remainder`, not a newly
chosen carrier. -/
theorem actual_fillings
    (D : WalledSurfaceCobordism.Data)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : Geometry.SimplicialComplex ℝ F) [Finite A.faces]
    (hA : IsPLBall 2 A.space) {k : F × ℝ → E3} {a b : ℝ}
    (R : ActualSurfaceProductCut.Data D.carrier A k a b)
    (hproper : ∀ p ∈ A.space ×ˢ Icc (0 : ℝ) 1,
      k p ∈ (boundaryComplex 3 D.carrier).space ↔ p.1 ∈ (boundaryComplex 2 A).space)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∀ S : Set E3, IsPLSphere 2 S → S ⊆ interior R.remainder.space →
      ∃ B : Set E3, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior R.remainder.space := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite R.neighborhood.faces := R.finite_neighborhood.to_subtype
  have hWclosed : IsClosed R.neighborhood.space := (isPolyhedron_space R.neighborhood).isClosed
  have hWreg : closure (interior R.neighborhood.space) = R.neighborhood.space :=
    le_antisymm ((closure_mono interior_subset).trans hWclosed.closure_subset)
      (R.neighborhood_manifold.subset_closure_interior_space (by simp [E3]))
  have hWconn : IsConnected R.neighborhood.space := by
    rw [R.neighborhood_space]
    exact (hA.isConnected.prod (isConnected_Icc hab.le)).image k
      R.product_map.isPiecewiseAffineOn.continuousOn
  have hAbd : IsPLSphere 1 (boundaryComplex 2 A).space :=
    isPLSphere_boundaryComplex_space_of_isPLBall A hA
  obtain ⟨x, hx⟩ := hAbd.nonempty
  have hxA : x ∈ A.space := boundaryComplex_space_subset 2 A hx
  have hfrontN : frontier D.carrier.space = (boundaryComplex 3 D.carrier).space := by
    simpa only [boundaryComplex_eq_canonical] using
      (frontier_space_eq_boundaryComplex_space_of_finrank
        (by simp [E3]) D.carrier D.manifold)
  have hanchor : ∃ y ∈ R.neighborhood.space, y ∉ interior D.carrier.space := by
    refine ⟨k (x, a), ?_, ?_⟩
    · exact R.neighborhood_space.symm.subset ⟨(x, a), ⟨hxA, le_rfl, hab.le⟩, rfl⟩
    · exact (hfrontN.symm.subset ((hproper (x, a) ⟨hxA, ha, hab.le.trans hb⟩).mpr hx)).2
  exact WalledAnnularCutFillings.filling_after_connected_cut D.fillings
    hWclosed hWreg hWconn hanchor R.remainder_space R.remainder_subset

end RauzyN4.WalledDiskCutFillings
