import RauzyN4.CapturedClosedCover
import RauzyN4.OriginalCrossStageCriterion
import RauzyN4.FrozenCapturedCrossStageGoal

/-! Once the old actual generator-capture stage has been reached, no
compression on the later INNER side upgrades the same layer to a connected
compact pi1-core and the same late boundary inclusion to a pi1-isomorphism.
The latter surjectivity is paid by a normal-form argument, not inferred from
genus or an asserted product collar. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.OriginalCapturedCrossStage
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces OriginalCompactLayer
open OriginalLayerMaps OriginalLayerExhaustion CrossStageGoal OriginalCrossStageCover
open OriginalCrossStageCollar OriginalSurfaceEssentiality ObstructedEssentialEndGoal
open OriginalEndPi1Goal CapturedCrossStageGoal TerminalCollarPrimitives
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_surface_pathConnected {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (D:EndSurfaceCore O hO p)(i:Index O):IsPathConnected (surface D i):=by
  let L:=surfaceComplex D i
  letI:LocallyPathConnectedSpace L.space:=InteriorHandlePi1.locallyPathConnectedSpace_finite_complex L
  letI:ConnectedSpace L.space:=isConnected_iff_connectedSpace.mp (surface_connected D i)
  letI:PathConnectedSpace L.space:=PathConnectedSpace.of_locallyPathConnectedSpace
  have hc:IsPathConnected L.space:=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  exact hc.image (coordinateChart_open p).continuous

theorem captured_later_boundary_surjective
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (m n:ℕ)(hmn:m < n)(i:Index O)
    (hcap:LayerCapture (sequence O hO p hp m) (sequence O hO p hp n) i)
    (hinner:∀b:surface (sequence O hO p hp n) i,Function.Injective (FundamentalGroup.map
      (laterInclusion _ _ (strict_nested O hO p hp hmn) i) b)):
    ∀b:surface (sequence O hO p hp n) i,Function.Surjective (FundamentalGroup.map (surfaceToBranch _ i) b):=by
  let C:=sequence O hO p hp m
  let D:=sequence O hO p hp n
  let hCD:=strict_nested O hO p hp hmn
  letI:PathConnectedSpace (surface D i):=isPathConnected_iff_pathConnectedSpace.mp
    (original_surface_pathConnected D i)
  obtain ⟨c⟩:=exists_original_late_surface_collar C D hCD i
  let P:=leftSide C D i
  let Q:=rightSide C D i
  let rP:C(P,carrier C D i):=⟨fun x=>⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let rQ:C(Q,closedEndBranch D i):=⟨fun x=>⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let jP:C(carrier C D i,P):=⟨fun y=>⟨⟨y.val,carrier_in_earlier_branch C D i y.property⟩,y.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let jQ:C(closedEndBranch D i,Q):=⟨fun y=>⟨⟨y.val,laterBranchSubset C D hCD i y.property⟩,y.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hl:∀s:surface D i,Function.Injective (FundamentalGroup.map
      (domainBoundaryInclusion c ((overlap C D hCD i).symm.subset.trans inter_subset_left)) s):=by
    intro s
    apply ClosedSideCarrierFaithful.injective_map_of_postcompose _ rP (laterInclusion C D hCD i)
    · rfl
    · exact hinner s
  have hr:∀s:surface D i,Function.Injective (FundamentalGroup.map
      (domainBoundaryInclusion c ((overlap C D hCD i).symm.subset.trans inter_subset_right)) s):=by
    intro s
    apply ClosedSideCarrierFaithful.injective_map_of_postcompose _ rQ (surfaceToBranch D i)
    · rfl
    · exact selected_original_branch_pi1_injective D hp i s
  have hpc:IsPathConnected P:=(OriginalEndLayerGenerators.layer_pathConnected O hO p hp m n hmn i).preimage_coe
    (carrier_in_earlier_branch C D i)
  have hqc:IsPathConnected Q:=(OriginalEssentialEndAllBasepoints.original_sequence_branch_pathConnected O hO p hp n i).preimage_coe
    (laterBranchSubset C D hCD i)
  have hs:∀b:P,Function.Surjective (FundamentalGroup.map (subsetToAmbient P) b):=by
    intro b g
    obtain ⟨w,hw⟩:=hcap (rP b) g
    refine ⟨FundamentalGroup.map jP (rP b) w,?_⟩
    have ht:FundamentalGroup.map (subsetToAmbient P) (jP (rP b))
        (FundamentalGroup.map jP (rP b) w)=FundamentalGroup.map (layerToBranch C D i) (rP b) w:=by
      induction w using Path.Homotopic.Quotient.ind with
      | mk a=>rfl
    exact ht.trans hw
  have hsurj:=CapturedClosedCover.right_boundary_surjective_of_left_captures c (cover C D hCD i)
    (overlap C D hCD i) (left_difference_dense C D hCD i) (right_difference_dense C D hCD i) hl hr hpc hqc hs
  intro b
  let f:=domainBoundaryInclusion c ((overlap C D hCD i).symm.subset.trans inter_subset_right)
  have hR:Function.Surjective (FundamentalGroup.map rQ (f b)):=
    CapturedCollarHelpers.retraction_map_surjective jQ rQ (fun _=>rfl) (surfaceToBranch D i b)
  exact CapturedCollarHelpers.composite_map_surjective f rQ b (hsurj b) hR

theorem captured_good_geometry
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (m n:ℕ)(hmn:m < n)(i:Index O)
    (hcap:LayerCapture (sequence O hO p hp m) (sequence O hO p hp n) i)
    (hinner:∀b:surface (sequence O hO p hp n) i,Function.Injective (FundamentalGroup.map
      (laterInclusion _ _ (strict_nested O hO p hp hmn) i) b)):
    GenuineCoreAndSurface (sequence O hO p hp m) (sequence O hO p hp n) (strict_nested O hO p hp hmn) i:=by
  obtain ⟨hW,hE⟩:=OriginalCrossStageCriterion.both_original_pieces_injective _ _ hp
    (strict_nested O hO p hp hmn) i hinner
  exact ⟨fun x=>⟨hW x,hcap x⟩,
    fun b=>⟨selected_original_branch_pi1_injective _ hp i b,
      captured_later_boundary_surjective O hO p hp m n hmn i hcap hinner b⟩,hE⟩

end RauzyN4.OriginalCapturedCrossStage
