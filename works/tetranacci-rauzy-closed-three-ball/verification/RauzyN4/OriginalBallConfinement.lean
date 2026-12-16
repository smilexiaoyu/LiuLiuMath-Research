import RauzyN4.EssentialAnchorSeparation
import RauzyN4.FrozenOriginalSphereConfinementGoal

/-! EVERY actual ambient filling with boundary in one original tail stays
in that SAME tail once the connected core contains a genuine essential
loop. We do not replace the ball, the end label, the chart or the core. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalBallConfinement
open R148ActualSphereCompactification
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalFiniteTails OriginalSphereConfinementGoal
open EssentialAnchorSeparation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree:=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem simply_connected_chart_ball (B:Set stablePlane)
    (hB:IsPLBall 3 (planeEuclideanHomeomorph '' B)) :
    SimplyConnectedSpace (chartMap p '' B) := by
  letI:SimplyConnectedSpace (planeEuclideanHomeomorph '' B):=hB.simplyConnectedSpace
  letI:SimplyConnectedSpace B:=(planeEuclideanHomeomorph.image B).toHomotopyEquiv.simplyConnectedSpace
  exact ((chartMap_openEmbedding p).isEmbedding.homeomorphImage B).symm.toHomotopyEquiv.simplyConnectedSpace

theorem original_filling_confined (C:EndSurfaceCore O hO p)(hp:p∉O)
    (he:EssentialLoop O C.carrier) : AllFillingsConfined O hO p C := by
  intro i B hBc hB hBO hfront
  let Q:Set SphereThree:=chartMap p '' B
  have hQ:IsCompact Q:=hBc.image (chartMap p).continuous
  letI:SimplyConnectedSpace Q:=simply_connected_chart_ball B hB
  have hQconn:IsConnected Q:=isConnected_iff_connectedSpace.mpr inferInstance
  have hCconn:IsConnected C.carrier:=C.connected.image (coordinateChart p) (coordinateChart_open p).continuous.continuousOn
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
  have havoid:Disjoint C.carrier Q:=essential_anchor_ball_avoided hCconn.isPreconnected he hBO hQ.isClosed hd
  have hQoutside:Q⊆C.carrierᶜ:=fun x hx hk=>disjoint_left.mp havoid hk hx
  have hnQ:Q≠univ:=by
    intro h
    exact hp (hBO (h.symm.subset (mem_univ p)))
  have hfrne:(frontier Q).Nonempty:=by
    apply nonempty_frontier_iff.mpr
    exact ⟨hQconn.nonempty,hnQ⟩
  obtain ⟨z,hz⟩:=hfrne
  have hzQ:z∈Q:=hQ.isClosed.frontier_subset hz
  have hzR:z∈region O C.carrier i:=(hfront (hfr.subset hz)).1
  have hsame:connectedComponentIn C.carrierᶜ z=region O C.carrier i:=
    (connectedComponentIn_eq hzR).symm
  have hQR:Q⊆region O C.carrier i:=hsame ▸
    hQconn.isPreconnected.subset_connectedComponentIn hzQ hQoutside
  exact fun x hx=>⟨hQR hx,hBO hx⟩

theorem one_anchor_for_all_later_fillings
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(b:O)
    [Nontrivial (FundamentalGroup O b)] :
    ∃N:ℕ,∀n:ℕ,N≤n → AllFillingsConfined O hO p (sequence O hO p hp n) := by
  obtain ⟨K,hK,_,hKO,he⟩:=exists_compact_essential_anchor O b
  obtain ⟨N,hN⟩:=sequence_compact_cofinal O hO p hp K hK hKO
  refine ⟨N,?_⟩
  intro n hn
  apply original_filling_confined _ hp
  exact essential_mono he ((hN.trans interior_subset).trans (sequence_mono O hO p hp hn))

end RauzyN4.OriginalBallConfinement
