import RauzyN4.CapLeafTailConfinement
import RauzyN4.FrozenOriginalLateLayerFillingGoal

/-! Actual compact interlayers inherit sphere filling from their earlier
open tail. The later ambient region contains an original complement point,
so no filling ball contained in O can swallow it. Consequently the SAME
ball stays in the SAME finite layer interior, not merely in the whole end. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalLayerSphereFilling
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalFiniteEnds
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalFiniteTails OriginalCompactLayer OriginalRegionLayerGeometry
open OriginalSphereConfinementGoal OriginalLateLayerFillingGoal OriginalTerminalTailFilling
open EssentialAnchorSeparation OriginalCleanEndExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree:=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem layer_filling_of_earlier_tail (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hfill:TailSphereFilling O hO p C) : LayerSphereFilling C D := by
  letI:=actualComplementFinite O hO
  intro i S hS hSin
  let W:=carrier C D i
  have hStail:chartMap p '' S⊆tail O C.carrier i:=by
    intro x hx
    have hi:=hSin hx
    exact ⟨((carrier_interior C D i).subset hi).1,
      carrier_inside_original C D i (interior_subset hi)⟩
  obtain ⟨B,hBc,hBS,hB,hBi⟩:=hfill i S hS hStail
  let Q:Set SphereThree:=chartMap p '' B
  have hQc:IsCompact Q:=hBc.image (chartMap p).continuous
  have hQO:Q⊆O:=fun x hx=>(hBi hx).2
  have hpW:p∉interior W:=fun hpw=>hp (carrier_inside_original C D i (interior_subset hpw))
  have hfrQ:frontier Q⊆interior W:=
    chart_cap_frontier (interior W) p hpW B hBc (fun x hx=>hSin ⟨x,hBS ▸ hx,rfl⟩)
  have hd:Disjoint (regionOf D i) (frontier Q):=by
    apply disjoint_left.mpr
    intro x hxR hxf
    have hh: x∈interior (carrier C D i):=hfrQ hxf
    exact ((carrier_interior C D i).subset hh).2 (subset_closure hxR)
  have hRout:regionOf D i⊆Qᶜ:=by
    rcases connected_avoiding_frontier
      (region_connected O D.carrier D.inside i).isPreconnected hQc.isClosed hd with hin|hout
    · have hr:(representative O i).val∈regionOf D i:=
        mem_connectedComponentIn (representative_outside_core O D.carrier D.inside i)
      exact ((representative O i).property (hQO (interior_subset (hin hr)))).elim
    · exact hout
  have hQW:Q⊆W:=by
    intro x hx
    exact ⟨subset_closure (hBi hx).1,fun hr=>hRout hr hx⟩
  refine ⟨B,hBc,hBS,hB,?_⟩
  intro x hx
  by_cases hi:x∈interior Q
  · exact interior_mono hQW hi
  · exact hfrQ ⟨subset_closure hx,hi⟩

theorem original_frozen_late_layers : FrozenOriginalLateLayerSphereFilling := by
  intro O hO p hp b hSF hnon
  letI:=hnon
  obtain ⟨N,hN⟩:=actual_uniform_nontrivial_terminal_tails O hO p hp b hSF
  exact ⟨N,fun m hm n _=>layer_filling_of_earlier_tail _ _ hp (hN m hm).2⟩

theorem clean_layer_filling (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (h:LayerSphereFilling C D) : LayerSphereFilling (clean C hp) (clean D hp) := by
  have he:∀i:Index O,carrier (clean C hp) (clean D hp) i=carrier C D i:=by
    intro i
    change closure (region O (clean C hp).carrier i)∩(region O (clean D hp).carrier i)ᶜ=
      closure (region O C.carrier i)∩(region O D.carrier i)ᶜ
    rw [clean_region,clean_region]
  intro i S hS hSin
  rw [he] at hSin
  obtain ⟨B,hBc,hBS,hB,hBi⟩:=h i S hS hSin
  refine ⟨B,hBc,hBS,hB,?_⟩
  rwa [he]

end RauzyN4.OriginalLayerSphereFilling
