import RauzyN4.FrozenGeometricEngulfingGoal

/-! The loop assumption is replaced by a genuine geometric obstruction.
A fixed compact set NOT contained in any actual PL ball in O obstructs
swallowing every later connected original core, including when pi1(O)=1. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalGeometricConfinement
open R148ActualSphereCompactification SphericalCoreDomains OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalFiniteTails OriginalComplementComponents
open OriginalSphereConfinementGoal GeometricEngulfingGoal EssentialAnchorSeparation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree:=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

def Unengulfable (O:Set SphereThree)(p:SphereThree)(K:Set SphereThree):Prop:=
  ∀B:Set stablePlane,IsCompact B → IsPLBall 3 (planeEuclideanHomeomorph '' B) →
    chartMap p '' B⊆O → ¬K⊆chartMap p '' B

theorem compact_obstruction_of_not_engulfing (O:Set SphereThree)(p:SphereThree)
    (h:¬BallEngulfing O p):
    ∃K:Set SphereThree,IsCompact K ∧ K⊆O ∧ Unengulfable O p K:=by
  by_contra hn
  apply h
  intro K hK hKO
  by_contra hb
  apply hn
  refine ⟨K,hK,hKO,?_⟩
  intro B hBc hPL hBO hKB
  exact hb ⟨B,hBc,hPL,hKB,hBO⟩

variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem same_original_filling_confined (C:EndSurfaceCore O hO p)(hp:p∉O)
    (hno:Unengulfable O p C.carrier):AllFillingsConfined O hO p C:=by
  intro i B hBc hB hBO hfront
  let Q:Set SphereThree:=chartMap p '' B
  have hQ:IsCompact Q:=hBc.image (chartMap p).continuous
  letI:SimplyConnectedSpace Q:=OriginalBallConfinement.simply_connected_chart_ball B hB
  have hQconn:IsConnected Q:=isConnected_iff_connectedSpace.mpr inferInstance
  have hCconn:IsConnected C.carrier:=C.connected.image (coordinateChart p)
    (coordinateChart_open p).continuous.continuousOn
  have hfr:frontier Q=chartMap p '' frontier B:=by
    have he:(chartMap p) ⁻¹' frontier Q=frontier B:=by
      rw [(chartMap_openEmbedding p).isOpenMap.preimage_frontier_eq_frontier_preimage
        (chartMap p).continuous,Set.preimage_image_eq _ (chartMap_openEmbedding p).injective]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y,hy,rfl⟩:=hQ.isClosed.frontier_subset hx
      exact ⟨y,he.subset hx,rfl⟩
    · rintro x ⟨y,hy,rfl⟩
      exact he.symm.subset hy
  have hd:Disjoint C.carrier (frontier Q):=by
    apply disjoint_left.mpr
    intro x hx hf
    exact connectedComponentIn_subset _ _ (hfront (hfr.subset hf)).1 hx
  have havoid:Disjoint C.carrier Q:=by
    rcases connected_avoiding_frontier hCconn.isPreconnected hQ.isClosed hd with hi|ho
    · exact (hno B hBc hB hBO (hi.trans interior_subset)).elim
    · exact disjoint_left.mpr (fun _ hc hq=>ho hc hq)
  have hQoutside:Q⊆C.carrierᶜ:=fun x hx hk=>disjoint_left.mp havoid hk hx
  have hnQ:Q≠univ:=by
    intro h;exact hp (hBO (h.symm.subset (mem_univ p)))
  have hfrne:(frontier Q).Nonempty:=nonempty_frontier_iff.mpr ⟨hQconn.nonempty,hnQ⟩
  obtain ⟨z,hz⟩:=hfrne
  have hzQ:z∈Q:=hQ.isClosed.frontier_subset hz
  have hzR:z∈region O C.carrier i:=(hfront (hfr.subset hz)).1
  have hsame:connectedComponentIn C.carrierᶜ z=region O C.carrier i:=
    (connectedComponentIn_eq hzR).symm
  have hQR:Q⊆region O C.carrier i:=hsame ▸
    hQconn.isPreconnected.subset_connectedComponentIn hzQ hQoutside
  exact fun x hx=>⟨hQR hx,hBO hx⟩

theorem eventual_geometric_anchor (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(h:¬BallEngulfing O p):
    ∃N:ℕ,PersistentBallObstruction O hO p hp N ∧
      ∀n:ℕ,N ≤ n → AllFillingsConfined O hO p (sequence O hO p hp n):=by
  obtain ⟨K,hK,hKO,hno⟩:=compact_obstruction_of_not_engulfing O p h
  obtain ⟨N,hN⟩:=sequence_compact_cofinal O hO p hp K hK hKO
  have ha:PersistentBallObstruction O hO p hp N:=by
    intro n hn B hBc hPL hBO hCB
    exact hno B hBc hPL hBO (((hN.trans interior_subset).trans
      (sequence_mono O hO p hp hn)).trans hCB)
  exact ⟨N,ha,fun n hn=>same_original_filling_confined _ hp (ha n hn)⟩

end RauzyN4.OriginalGeometricConfinement
