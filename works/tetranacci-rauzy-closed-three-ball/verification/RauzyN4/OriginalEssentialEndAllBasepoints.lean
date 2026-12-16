import RauzyN4.ObstructedEssentialEndsCertified

/-! Every original closed branch is path connected by the ALREADY PAID
compact capture in actual finite path-connected layers. This permits honest
basepoint transport; no hidden connected-end hypothesis is added. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEssentialEndAllBasepoints
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open ObstructedEssentialEndGoal OriginalSurfaceEssentiality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem original_sequence_branch_pathConnected
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ)(i:Index O):
    IsPathConnected (closedEndBranch (sequence O hO p hp m) i):=by
  let C:=sequence O hO p hp m
  have hne:(closedEndBranch C i).Nonempty:=(surface_nonempty C i).mono subset_union_left
  obtain ⟨x,hx⟩:=hne
  refine ⟨x,hx,?_⟩
  intro y hy
  obtain ⟨n,hmn,hpair⟩:=OriginalLayerExhaustion.compact_capture O hO p hp m i {x,y}
    (isCompact_singleton.insert x) (by
      intro z hz
      rcases mem_insert_iff.mp hz with rfl|hz
      · exact hx
      · have he:z=y:=mem_singleton_iff.mp hz
        exact he.symm ▸ hy)
  exact ((OriginalEndLayerGenerators.layer_pathConnected O hO p hp m n hmn i).joinedIn x
    (hpair (mem_insert x {y})) y (hpair (mem_insert_of_mem x (mem_singleton y)))).mono
      (OriginalCompactLayer.carrier_in_earlier_branch _ _ i)

theorem all_original_end_basepoints_nontrivial
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ)(i:Index O)
    (h:EssentialEndCore (sequence O hO p hp m))
    (x:closedEndBranch (sequence O hO p hp m) i):
    Nontrivial (FundamentalGroup (closedEndBranch (sequence O hO p hp m) i) x):=by
  let C:=sequence O hO p hp m
  obtain ⟨a,ha⟩:=surface_nonempty C i
  let b:surface C i:=⟨a,ha⟩
  letI:= (h i).2.2 b
  letI:PathConnectedSpace (closedEndBranch C i):=
    isPathConnected_iff_pathConnectedSpace.mp (original_sequence_branch_pathConnected O hO p hp m i)
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (surfaceToBranch C i b) x).injective.nontrivial

end RauzyN4.OriginalEssentialEndAllBasepoints
