import RauzyN4.OriginalCrossStageCollar

/-! Exact cross-stage criterion, using only the paid exterior boundary
injection and an actually produced collar in the ORIGINAL closed end.
The result is an equivalence, not an unproved inner-compression hypothesis. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.OriginalCrossStageCriterion
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerMaps CrossStageGoal OriginalCrossStageCover
open OriginalCrossStageCollar TerminalCollarPrimitives
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem later_map_triangle (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)(b:surface D i):
    (FundamentalGroup.map (layerToBranch C D i) (laterInclusion C D hCD i b)).comp
      (FundamentalGroup.map (laterInclusion C D hCD i) b)=
    (FundamentalGroup.map (transition C D hCD i) (surfaceToBranch D i b)).comp
      (FundamentalGroup.map (surfaceToBranch D i) b):=by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk a=>rfl

theorem later_inner_of_transition_injective (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)(b:surface D i)
    (h:Function.Injective (FundamentalGroup.map (transition C D hCD i) (surfaceToBranch D i b))):
    Function.Injective (FundamentalGroup.map (laterInclusion C D hCD i) b):=by
  intro g z he
  apply selected_original_branch_pi1_injective D hp i b
  apply h
  have htri:=later_map_triangle C D hCD i b
  have hh:=congrArg (fun f=>f g) htri
  have hz:=congrArg (fun f=>f z) htri
  exact hh.symm.trans ((congrArg (FundamentalGroup.map (layerToBranch C D i) _) he).trans hz)

theorem both_original_pieces_injective (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)
    (hinner:∀b:surface D i,Function.Injective (FundamentalGroup.map (laterInclusion C D hCD i) b)):
    (∀x:carrier C D i,Function.Injective (FundamentalGroup.map (layerToBranch C D i) x)) ∧
    (∀x:closedEndBranch D i,Function.Injective (FundamentalGroup.map (transition C D hCD i) x)):=by
  obtain ⟨c⟩:=exists_original_late_surface_collar C D hCD i
  let P:=leftSide C D i
  let Q:=rightSide C D i
  let rP:C(P,carrier C D i):=⟨fun x=>⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let rQ:C(Q,closedEndBranch D i):=⟨fun x=>⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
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
  have hg:=TerminalCollaredCover.injective_of_collared_closed_cover c (cover C D hCD i)
    (overlap C D hCD i) (left_difference_dense C D hCD i) (right_difference_dense C D hCD i) hl hr
  constructor
  · intro x
    let j:C(carrier C D i,P):=⟨fun y=>⟨⟨y.val,carrier_in_earlier_branch C D i y.property⟩,y.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    have hj:=injective_fundamentalGroup_map_of_leftInverse j rP (fun _=>rfl) x
    intro g z he
    apply hj
    apply hg.1 (j x)
    have ht(w:FundamentalGroup (carrier C D i) x):
        FundamentalGroup.map (subsetToAmbient P) (j x) (FundamentalGroup.map j x w)=
        FundamentalGroup.map (layerToBranch C D i) x w:=by
      induction w using Path.Homotopic.Quotient.ind with
      | mk a=>rfl
    rw [ht g,ht z,he]
  · intro x
    let j:C(closedEndBranch D i,Q):=⟨fun y=>⟨⟨y.val,laterBranchSubset C D hCD i y.property⟩,y.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    have hj:=injective_fundamentalGroup_map_of_leftInverse j rQ (fun _=>rfl) x
    intro g z he
    apply hj
    apply hg.2 (j x)
    have ht(w:FundamentalGroup (closedEndBranch D i) x):
        FundamentalGroup.map (subsetToAmbient Q) (j x) (FundamentalGroup.map j x w)=
        FundamentalGroup.map (transition C D hCD i) x w:=by
      induction w using Path.Homotopic.Quotient.ind with
      | mk a=>rfl
    rw [ht g,ht z,he]

theorem original_frozen_criterion:FrozenOriginalTransitionCriterion:=by
  intro O hO p hp C D hCD i
  constructor
  · intro h b
    exact later_inner_of_transition_injective C D hp hCD i b (h (surfaceToBranch D i b))
  · intro h
    exact (both_original_pieces_injective C D hp hCD i h).2

end RauzyN4.OriginalCrossStageCriterion
