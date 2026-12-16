import RauzyN4.FrozenRetainedInnerCoreGoal

/-! Retention transports through an OPEN embedding without replacing the
filling ball. This produces chartwise sphere fillings in the same image
carrier, even when the terminal core has several connected components. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedChartFillings
open SphericalCoreDomains R148ActualSphereCompactification OriginalPLSurfaceCore
open BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem retains_image {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]
    (f:X→Y)(hf:IsOpenEmbedding f){A T:Set X}(h:Retains A T):Retains (f '' A) (f '' T):=by
  refine ⟨image_mono h.1,?_⟩
  intro Q hQc hQA hfr
  have hpre:f ⁻¹' Q⊆interior A:=by
    have hh:=preimage_mono (f:=f) hQA
    rw [hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous,
      preimage_image_eq _ hf.injective] at hh
    exact hh
  have hpref:frontier (f ⁻¹' Q)⊆interior T:=by
    have hh:=preimage_mono (f:=f) hfr
    rw [hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
      hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous,
      preimage_image_eq _ hf.injective] at hh
    exact hh
  have hr:=h.2 (f ⁻¹' Q) (hQc.preimage hf.continuous) hpre hpref
  intro x hx
  obtain ⟨y,hy,rfl⟩:=interior_subset (hQA hx)
  have hyi:y∈interior T:=hr hx
  exact interior_maximal (image_mono interior_subset) (hf.isOpenMap _ isOpen_interior) ⟨y,hyi,rfl⟩

def ChartSphereFilling (p:SphereThree)(A:Set R3Coordinates):Prop:=
  ∀S:Set stablePlane,IsPLSphere 2 (planeEuclideanHomeomorph '' S) →
    chartMap p '' S⊆interior (coordinateChart p '' A) →
    ∃B:Set stablePlane,IsCompact B ∧ frontier B=S ∧
      IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧
      chartMap p '' B⊆interior (coordinateChart p '' A)

theorem chart_filling_of_retained (p:SphereThree){A T:Set R3Coordinates}
    (h:Retains A T)(hfill:ChartSphereFilling p A):ChartSphereFilling p T:=by
  intro S hS hST
  have hr:=retains_image (coordinateChart p) (coordinateChart_open p) h
  obtain ⟨B,hBc,hBS,hB,hBA⟩:=hfill S hS (hST.trans (interior_mono hr.1))
  have hq:IsClosed (chartMap p '' B):=(hBc.image (chartMap p).continuous).isClosed
  have hfr:frontier (chartMap p '' B)⊆interior (coordinateChart p '' T):=by
    have he:(chartMap p) ⁻¹' frontier (chartMap p '' B)=frontier B:=by
      rw [(chartMap_openEmbedding p).isOpenMap.preimage_frontier_eq_frontier_preimage (chartMap p).continuous,
        preimage_image_eq _ (chartMap_openEmbedding p).injective]
    intro x hx
    obtain ⟨y,hy,rfl⟩:=hq.frontier_subset hx
    exact hST ⟨y,hBS ▸ he.subset hx,rfl⟩
  exact ⟨B,hBc,hBS,hB,hr.2 _ hq hBA hfr⟩

end RauzyN4.RetainedChartFillings
