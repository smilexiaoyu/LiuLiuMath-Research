import RauzyN4.OriginalFaithfulSlabGeometry

/-! The interior of the literal slab is the earlier actual open tail
minus the later actual closed tail.  All maps use the original domain. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalFaithfulEndSystem
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalIncompressibleEndSurfaces
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

theorem System.openTailWithin_image (d : System O hO p hp) (j : ℕ) (i : Index O) :
    (Subtype.val : O → SphereThree) '' d.openTailWithin j i = d.tail j i := by
  have hTO : d.tail j i ⊆ O := fun x hx => (branchSubsetExterior _ i hx.1).1
  rw [openTailWithin, Subtype.image_preimage_coe, inter_eq_right.mpr hTO]

theorem System.slabWithin_interior (d : System O hO p hp)
    (j k : ℕ) (i : Index O) :
    interior (d.slabWithin j k i) = d.openTailWithin j i \ d.closedTailWithin k i :=
  NestedRegionLayer.layer_interior _ _ (d.interior_closedTailWithin j i)

theorem System.slab_interior (d : System O hO p hp)
    (j k : ℕ) (i : Index O) :
    interior (d.slab j k i) = d.tail j i \ d.closedTail k i := by
  have hf := hO.open_domain.isOpenEmbedding_subtypeVal
  have hi : (Subtype.val : O → SphereThree) '' interior (d.slabWithin j k i) =
      interior (d.slab j k i) := by
    apply Set.Subset.antisymm (hf.isOpenMap.image_interior_subset _)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := interior_subset hx
    refine ⟨y, ?_, rfl⟩
    have hp' := (preimage_interior_subset_interior_preimage hf.continuous) hx
    simpa only [slab, preimage_image_eq _ Subtype.val_injective] using hp'
  rw [← hi, d.slabWithin_interior j k i, Set.image_sdiff Subtype.val_injective,
    d.openTailWithin_image j i, d.closedTailWithin_image k i]

end RauzyN4.OriginalFaithfulEndSystem
