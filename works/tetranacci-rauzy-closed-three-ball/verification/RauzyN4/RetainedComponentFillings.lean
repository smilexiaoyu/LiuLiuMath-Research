import RauzyN4.RetainedChartFillings

/-! Every finite terminal component inherits the actual filling, rather
than merely the disconnected union. Connectedness and the unchanged sphere
force the already chosen ball into that same component and its INTERIOR. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedComponentFillings
open SphericalCoreDomains R148ActualSphereCompactification OriginalPLSurfaceCore
open RetainedChartFillings
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem component_sphere_filling (p:SphereThree)
    (N:Geometry.SimplicialComplex ℝ R3Coordinates)[Finite N.faces]
    (hfill:ChartSphereFilling p N.space)(a:ConnectedComponents N.space):
    ChartSphereFilling p (connectedComponentComplex N a).space:=by
  let A: Set R3Coordinates:=(connectedComponentComplex N a).space
  have hAN:A⊆N.space:=ActualCoreComponents.component_subset N a
  intro S hS hSin
  have hin:chartMap p '' S⊆interior (coordinateChart p '' N.space):=
    hSin.trans (interior_mono (image_mono hAN))
  obtain ⟨B,hBc,hBS,hB,hBi⟩:=hfill S hS hin
  let Q:Set SphereThree:=chartMap p '' B
  have hQc:IsClosed Q:=(hBc.image (chartMap p).continuous).isClosed
  letI:SimplyConnectedSpace Q:=OriginalBallConfinement.simply_connected_chart_ball B hB
  have hQconn:IsConnected Q:=isConnected_iff_connectedSpace.mpr inferInstance
  let P:Set R3Coordinates:=coordinateChart p ⁻¹' Q
  have hQN:Q⊆coordinateChart p '' N.space:=hBi.trans interior_subset
  have him:coordinateChart p '' P=Q:=image_preimage_eq_of_subset (hQN.trans (image_subset_range _ _))
  have hPc:IsConnected P:=by
    have hc:IsConnected (coordinateChart p '' P):=him.symm ▸ hQconn
    exact ⟨image_nonempty.mp hc.nonempty,(coordinateChart_open p).isEmbedding.isInducing.isPreconnected_image.mp hc.isPreconnected⟩
  have hPN:P⊆N.space:=by
    intro y hy
    obtain ⟨z,hz,he⟩:=hQN hy
    exact (coordinateChart_open p).injective he ▸ hz
  obtain ⟨s,hs⟩:=image_nonempty.mp hS.isConnected.nonempty
  obtain ⟨y,hy,he⟩:=interior_subset (hSin ⟨s,hs,rfl⟩)
  have hyP:y∈P:=by
    change coordinateChart p y∈Q
    rw [he]
    exact ⟨s,hBc.isClosed.frontier_subset (hBS.symm ▸ hs),rfl⟩
  have hPA:P⊆A:=MixedCoreDiskGeometry.connected_subset_component_of_meets N a hPc hPN ⟨y,hyP,hy⟩
  have hQA:Q⊆coordinateChart p '' A:=him.symm.subset.trans (image_mono hPA)
  have hfr:frontier Q⊆interior (coordinateChart p '' A):=by
    have he:(chartMap p) ⁻¹' frontier Q=frontier B:=by
      rw [(chartMap_openEmbedding p).isOpenMap.preimage_frontier_eq_frontier_preimage (chartMap p).continuous,
        preimage_image_eq _ (chartMap_openEmbedding p).injective]
    intro z hz
    obtain ⟨u,hu,rfl⟩:=hQc.frontier_subset hz
    exact hSin ⟨u,hBS ▸ he.subset hz,rfl⟩
  refine ⟨B,hBc,hBS,hB,?_⟩
  intro z hz
  by_cases hi:z∈interior Q
  · exact interior_mono hQA hi
  · exact hfr ⟨subset_closure hz,hi⟩

end RauzyN4.RetainedComponentFillings
