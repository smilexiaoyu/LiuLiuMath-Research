import RauzyN4.FrozenCrossStageGoal

/-! The literal closed cover of the original EARLY closed end by its
finite interlayer and the LATE closed end. The shared later surface is
interior to the early end. The early root is NOT doubled or moved. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCrossStageCover
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalFiniteTails OriginalIncompressibleEndSurfaces
open OriginalRegionLayerGeometry OriginalCompactLayer OriginalLayerMaps CrossStageGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def leftSide (C D:EndSurfaceCore O hO p)(i:Index O):Set (closedEndBranch C i):=
  (Subtype.val:closedEndBranch C i→SphereThree) ⁻¹' carrier C D i

def rightSide (C D:EndSurfaceCore O hO p)(i:Index O):Set (closedEndBranch C i):=
  (Subtype.val:closedEndBranch C i→SphereThree) ⁻¹' closedEndBranch D i

def rimInclusion (C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)(i:Index O):
    C(surface D i,closedEndBranch C i):=
  (transition C D hCD i).comp (surfaceToBranch D i)

theorem cover (C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)(i:Index O):
    leftSide C D i∪rightSide C D i=univ:=by
  apply eq_univ_of_forall
  intro x
  exact (branch_decomposition C D hCD i).subset x.property

theorem overlap (C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)(i:Index O):
    leftSide C D i∩rightSide C D i=range (rimInclusion C D hCD i):=by
  ext x
  constructor
  · intro hx
    exact ⟨⟨x.val,(branch_overlap C D hCD i).subset hx⟩,rfl⟩
  · rintro ⟨s,rfl⟩
    exact (branch_overlap C D hCD i).symm.subset s.property

theorem left_difference_dense (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O):
    closure (leftSide C D i\rightSide C D i)=leftSide C D i:=by
  let W:=carrier C D i
  let F:=closedEndBranch D i
  have hinside:interior W⊆W\F:=by
    intro x hx
    refine ⟨interior_subset hx,?_⟩
    intro hf
    have hd: x∈closure (regionOf D i):=((closedEndBranch_eq_original_relative_closure D i).subset hf).1
    exact ((carrier_interior C D i).subset hx).2 hd
  have hcl:closure (W\F)=W:=by
    apply Subset.antisymm (closure_minimal sdiff_subset (isClosed_carrier C D i))
    exact (carrier_regular C D hCD i).symm.subset.trans (closure_mono hinside)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have him:(Subtype.val:closedEndBranch C i→SphereThree) ''
      (leftSide C D i\rightSide C D i)=W\F:=by
    change (Subtype.val:closedEndBranch C i→SphereThree) ''
      ((Subtype.val:closedEndBranch C i→SphereThree) ⁻¹' (W\F))=W\F
    apply image_preimage_eq_of_subset
    rw [Subtype.range_val]
    exact sdiff_subset.trans (carrier_in_earlier_branch C D i)
  rw [him,hcl]
  rfl

theorem right_difference_dense (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O):
    closure (rightSide C D i\leftSide C D i)=rightSide C D i:=by
  let E:=closedEndBranch C i
  let R:=regionOf D i
  have him:(Subtype.val:E→SphereThree) '' (rightSide C D i\leftSide C D i)=R∩O:=by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      have hd:=(closedEndBranch_eq_original_relative_closure D i).subset hy
      refine ⟨?_,hd.2⟩
      by_contra hr
      exact hn ⟨subset_closure (later_ambient_closure_inside C D hCD i hd.1),hr⟩
    · rintro ⟨hr,ho⟩
      have hxD:x∈closedEndBranch D i:=(closedEndBranch_eq_original_relative_closure D i).symm.subset
        ⟨subset_closure hr,ho⟩
      exact ⟨⟨x,laterBranchSubset C D hCD i hxD⟩,⟨hxD,fun hw=>hw.2 hr⟩,rfl⟩
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,him]
  ext x
  constructor
  · intro hx
    exact (closedEndBranch_eq_original_relative_closure D i).symm.subset
      ⟨closure_mono inter_subset_left hx,(branchSubsetExterior C i x.property).1⟩
  · intro hx
    have hd:=(closedEndBranch_eq_original_relative_closure D i).subset hx
    have hcl:x.val∈closure (O∩R):=hO.open_domain.inter_closure ⟨hd.2,hd.1⟩
    change x.val∈closure (R∩O)
    simpa only [inter_comm] using hcl

end RauzyN4.OriginalCrossStageCover
