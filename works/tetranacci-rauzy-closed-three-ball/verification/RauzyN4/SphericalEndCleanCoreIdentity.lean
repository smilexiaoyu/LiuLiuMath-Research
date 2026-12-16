import RauzyN4.OriginalEndSphereEngulfing

/-! A single selected spherical end identifies the cleaned ORIGINAL core
with the very filling ball, and forces exactly one original complement
label. Conversely multiple labels produce an explicit compact obstruction
from the already chosen core, without an undecidable search for a witness. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.SphericalEndCleanCoreIdentity
open R148ActualSphereCompactification
open SphericalCoreDomains FiniteCapDecomposition OriginalFiniteEnds
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalFiniteTails OriginalRegionLayerGeometry OriginalCleanEndExhaustion
open GeometricEngulfingGoal ObstructedEssentialEndGoal OriginalEndSphereEngulfing
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree:=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem complement_labels_trivial_of_core_in_ball (C:EndSurfaceCore O hO p)
    (B:Set stablePlane)(hB:IsPLBall 3 (planeEuclideanHomeomorph '' B))
    (hBO:chartMap p '' B⊆O)(hCB:C.carrier⊆chartMap p '' B):Subsingleton (Index O):=by
  letI:=actualComplementFinite O hO
  refine ⟨?_⟩
  intro i j
  let Q:Set SphereThree:=chartMap p '' B
  have hi:(representative O i).val∈Qᶜ:=fun h=> (representative O i).property (hBO h)
  have hj:(representative O j).val∈Qᶜ:=fun h=> (representative O j).property (hBO h)
  have hqi:Qᶜ⊆regionOf C i:=(OriginalPLBallComplementConnected.original_chart_ball_complement p B hB).isPreconnected.subset_connectedComponentIn hi (compl_subset_compl.mpr hCB)
  by_contra hij
  have hjr:(representative O j).val∈regionOf C j:=mem_connectedComponentIn (representative_outside_core O C.carrier C.inside j)
  exact disjoint_left.mp (regions_disjoint O hO.open_domain C.carrier C.inside
    (originalBase O hO) C.contains_separator hij) (hqi hj) hjr

theorem multiple_ends_core_unengulfable (C:EndSurfaceCore O hO p)[Nontrivial (Index O)]:
    OriginalGeometricConfinement.Unengulfable O p C.carrier:=by
  intro B _ hB hBO hCB
  letI:=complement_labels_trivial_of_core_in_ball C B hB hBO hCB
  exact false_of_nontrivial_of_subsingleton (Index O)

theorem engulfing_forces_one_original_complement (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(h:BallEngulfing O p):Subsingleton (Index O):=by
  let C:=sequence O hO p hp 0
  obtain ⟨B,_,hB,hCB,hBO⟩:=h C.carrier (core_compact C) C.inside
  exact complement_labels_trivial_of_core_in_ball C B hB hBO hCB

theorem sphere_clean_core_exact (C:EndSurfaceCore O hO p)(hp:p∉O)
    (hSF:ChartwiseSphereFilling O)(i:Index O)(hs:IsPLSphere 2 (surfaceComplex C i).space):
    ∃B:Set stablePlane,IsCompact B ∧ IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧
      chartMap p '' B⊆O ∧ (clean C hp).carrier=chartMap p '' B ∧
      regionOf C i=(chartMap p '' B)ᶜ ∧ Subsingleton (Index O):=by
  letI:=actualComplementFinite O hO
  obtain ⟨B,hBc,hB,hBO,_,hR,hCB⟩:=selected_sphere_engulfs_original_core C hp hSF i hs
  have hsingle:=complement_labels_trivial_of_core_in_ball C B hB hBO hCB
  letI:=hsingle
  have hf:filledCore O C.carrier=chartMap p '' B:=by
    change (⋃j:Index O,region O C.carrier j)ᶜ=chartMap p '' B
    have hu:(⋃j:Index O,region O C.carrier j)=region O C.carrier i:=by
      apply Subset.antisymm
      · apply iUnion_subset
        intro j
        rw [Subsingleton.elim j i]
      · exact subset_iUnion _ i
    rw [hu]
    change (regionOf C i)ᶜ=chartMap p '' B
    rw [hR,compl_compl]
  exact ⟨B,hBc,hB,hBO,(clean_carrier C hp).trans hf,hR,hsingle⟩

end RauzyN4.SphericalEndCleanCoreIdentity
