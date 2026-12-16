import RauzyN4.SuppliedDiskRetainedSurgery
import RauzyN4.FrozenOriginalRetainedLayerGoal

/-! Execute the very supplied late disk inside the original finite layer.
The actual support contains that disk, avoids the unchanged early surface,
and every old carrier point outside the support is preserved. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalSuppliedDiskOperation
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalRelativeLayerSource ObstructedEssentialEndGoal OriginalSurfaceEssentiality
open MixedCoreGoal RelativeInnerCoreGoal RelativeBoundaryProtection OriginalRetainedLayerGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_supplied_disk:FrozenOriginalSuppliedDiskOperation:=by
  intro O hO p hp C D hCD i K r hr hKW hfront hbd hnon
  obtain ⟨N,hNc,hNs,_,hNp⟩:=exists_original_protected_source C D hp hCD i
  let L:=surfaceComplex D i
  let A:=surfaceComplex C i
  have hdim:Module.finrank ℝ R3Coordinates=3:=by simp [R3Coordinates]
  have hb:(boundaryComplex 3 N.complex).space=A.space∪L.space:=by
    rw [←frontier_space_eq_boundaryComplex_space_of_finrank hdim N.complex N.manifold]
    change frontier N.carrier=A.space∪L.space
    rw [hNs,coordinate_frontier C D hCD i]
    rfl
  have hd:Disjoint L.space A.space:=
    ((Set.disjoint_image_iff (coordinateChart_open p).injective).mp (surfaces_disjoint C D hCD i)).symm
  obtain ⟨c,hc⟩:=component_of_closed_partition (boundaryComplex 3 N.complex)
    (surface_connected D i) (isPolyhedron_space L).isClosed (isPolyhedron_space A).isClosed
    hd (hb.trans (union_comm _ _))
  obtain ⟨j,hj,hinj⟩:=hNp
  have hjc:j≠c:=by
    intro he
    have heq:A.space=L.space:=hj.symm.trans (he ▸ hc)
    obtain ⟨z,hz⟩:=(surface_connected C i).nonempty
    exact disjoint_left.mp hd (heq.subset hz) hz
  obtain ⟨hbc,hnc⟩:=MixedCoreDiskGeometry.essential_rim_transport hc.symm hbd hnon
  have hKfront:K∩frontier N.carrier=r '' stdSimplexBoundary 2:=by rwa [hNs]
  obtain ⟨T,B,hstep,hret,hball,hKB,hBN,hBS,hg⟩:=
    SuppliedDiskRetainedSurgery.operate_supplied_disk hdim N c K r hr
      (hKW.trans hNs.symm.subset) hKfront hbc hnc j hjc
  have hBroot:Disjoint B (rootCoordinates C i):=hj ▸ hBS
  have hroot:rootCoordinates C i⊆Bᶜ:=fun x hx=>disjoint_right.mp hBroot hx
  have hprot:Protected (rootCoordinates C i) T:=protected_of_shrinking_germ N T hdim _
    ⟨j,hj,hinj⟩ hret.1 Bᶜ hball.isPolyhedron.isClosed.isOpen_compl hroot hg
  exact ⟨N,T,B,hNs,⟨j,hj,hinj⟩,hstep,hret,hball,hKB,hBN,hBroot,hg,hprot,
    MixedCoreSaturationCertified.actual_component_step_strict hdim hstep⟩

theorem previous_finite_obstruction_can_be_operated
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)(i:Index O)
    (h:CrossStageDiskGoal.FiniteLateObstruction C D hCD i):
    ∃(K:Set R3Coordinates)(r:(Fin 3→ℝ)→R3Coordinates),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) K ∧ K⊆coordinateCarrier C D i ∧
      K∩frontier (coordinateCarrier C D i)=r '' stdSimplexBoundary 2 ∧
      PerformedOriginalDisk C D i K:=by
  obtain ⟨K,r,hr,hKW,hfront,_,hbd,hnon⟩:=h.2
  exact ⟨K,r,hr,hKW,hfront,original_frozen_supplied_disk O hO p hp C D hCD i K r hr hKW hfront hbd hnon⟩

end RauzyN4.OriginalSuppliedDiskOperation
