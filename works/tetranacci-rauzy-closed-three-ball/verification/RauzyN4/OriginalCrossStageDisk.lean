import RauzyN4.OriginalCrossStageCriterion
import RauzyN4.FrozenCrossStageDiskGoal

/-! Failure of the original cross-stage inclusion has an actual finite PL
disk witness in the unchanged original interlayer, not just an abstract
kernel element. The only Loop Theorem used is the accepted pinned theorem. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCrossStageDisk
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces OriginalCompactLayer
open OriginalLayerMaps OriginalLayerPolyhedron OriginalLayerManifold
open ObstructedEssentialEndGoal OriginalSurfaceEssentiality CrossStageGoal CrossStageDiskGoal
open RelativeBoundaryProtection
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem disk_of_later_inner_failure (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)
    (hbad:¬∀b:surface D i,Function.Injective (FundamentalGroup.map (laterInclusion C D hCD i) b)):
    ActualLateDisk C D i:=by
  obtain ⟨R,hRf,hR,_,hRsp,him,_⟩:=exists_original_PL_layer C D hp hCD i
  letI:Finite R.faces:=hRf.to_subtype
  let L:=surfaceComplex D i
  let A:=surfaceComplex C i
  have hdim:Module.finrank ℝ R3Coordinates=3:=by simp [R3Coordinates]
  have hbd:(boundaryComplex 3 R).space=A.space∪L.space:=by
    rw [←frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR,hRsp,coordinate_frontier C D hCD i]
    rfl
  have hdis:Disjoint L.space A.space:=
    ((Set.disjoint_image_iff (coordinateChart_open p).injective).mp (surfaces_disjoint C D hCD i)).symm
  obtain ⟨j,hj⟩:=component_of_closed_partition (boundaryComplex 3 R)
    (surface_connected D i) (isPolyhedron_space L).isClosed (isPolyhedron_space A).isClosed
    hdis (hbd.trans (union_comm _ _))
  have hLR:L.space⊆R.space:=
    (subset_union_right.trans hbd.symm.subset).trans (boundaryComplex_space_subset 3 R)
  have hbadR:¬∀x:L.space,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hLR) x):=by
    intro hgood
    apply hbad
    have hh:=EmbeddedInclusionFaithful.image_inclusion_injective (coordinateChart p)
      (coordinateChart_open p).isEmbedding hLR hgood
    exact OriginalBallExterior.transport_inclusion_injective rfl him
      (image_mono hLR) (later_surface_subset C D hCD i) hh
  push_neg at hbadR
  obtain ⟨x,hx⟩:=hbadR
  have hk:∃g:FundamentalGroup L.space x,g≠1 ∧
      FundamentalGroup.map (ContinuousMap.inclusion hLR) x g=1:=by
    by_contra hn
    apply hx
    apply (injective_iff_map_eq_one _).mpr
    intro g hg
    by_contra hne
    exact hn ⟨g,hne,hg⟩
  obtain ⟨g,hg,hnull⟩:=hk
  obtain ⟨γ,hγ,hγnull⟩:=exists_non_nullhomotopic_freeLoop_of_nontrivial_fundamentalGroup_kernel
    (ContinuousMap.inclusion hLR) x g hg hnull
  have hloop:=RelativeSurfaceCore.pinned_loop_theorem R inferInstance hR
    (EssentialDiskBridge.orientable_of_actual_three_dimensional_embedding R hR hdim) j
  let P:Set R3Coordinates→Prop:=fun S=>
    ∀(hS:S⊆R.space)(δ:freeLoop S),((ContinuousMap.inclusion hS).comp δ).Nullhomotopic →
      ¬δ.Nullhomotopic → ∃(K:Set R3Coordinates)(r:(Fin 3→ℝ)→R3Coordinates),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) K ∧ K⊆R.space ∧
        K∩(boundaryComplex 3 R).space=r '' stdSimplexBoundary 2 ∧
        ∃hbd:r '' stdSimplexBoundary 2⊆S,¬(ContinuousMap.inclusion hbd).Nullhomotopic
  have hloop':P (connectedComponentComplex (boundaryComplex 3 R) j).space:=hloop
  have hloopL:P L.space:=Eq.mp (congrArg P hj) hloop'
  obtain ⟨K,r,hr,hKR,hKbd,hrL,hnon⟩:=hloopL hLR γ hγnull hγ
  have hfront:K∩frontier (coordinateCarrier C D i)=r '' stdSimplexBoundary 2:=by
    rw [←hRsp,frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR]
    exact hKbd
  have hKA:Disjoint K A.space:=by
    apply disjoint_left.mpr
    intro z hz ha
    have hb:z∈(boundaryComplex 3 R).space:=hbd.symm.subset (Or.inl ha)
    exact disjoint_left.mp hdis (hrL (hKbd.subset ⟨hz,hb⟩)) ha
  exact ⟨K,r,hr,hKR.trans hRsp.subset,hfront,hKA,hrL,hnon⟩

theorem original_frozen_obstruction:FrozenOriginalFiniteObstruction:=by
  intro O hO p hp C D hCD i hbad
  have hi:¬∀b:surface D i,Function.Injective (FundamentalGroup.map (laterInclusion C D hCD i) b):=by
    intro h
    exact hbad ((OriginalCrossStageCriterion.both_original_pieces_injective C D hp hCD i h).2)
  refine ⟨?_,disk_of_later_inner_failure C D hp hCD i hi⟩
  push_neg at hi
  obtain ⟨b,hb⟩:=hi
  by_contra hn
  apply hb
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  by_contra hne
  exact hn ⟨b,g,hne,hg⟩

/-- The obstruction really contradicts the original transition injection;
its group witness is nonzero in the SAME later original end. -/
theorem obstruction_forces_original_transition_failure (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)(h:FiniteLateObstruction C D hCD i):
    ¬∀x:closedEndBranch D i,Function.Injective (FundamentalGroup.map (transition C D hCD i) x):=by
  intro ht
  obtain ⟨b,g,hg,hn⟩:=h.1
  have hi:=OriginalCrossStageCriterion.later_inner_of_transition_injective C D hp hCD i b
    (ht (surfaceToBranch D i b))
  exact hg (hi (hn.trans (map_one _).symm))

end RauzyN4.OriginalCrossStageDisk
