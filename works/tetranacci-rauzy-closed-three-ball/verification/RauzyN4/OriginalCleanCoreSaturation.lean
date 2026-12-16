import RauzyN4.OriginalCleanCorePL

/-! Filling compact cavities preserves exterior saturation. Any forbidden
disk for the filled core would be the same disk for the old original core,
with the same actual essential rim on a retained original boundary surface. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCleanCoreSaturation
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalSurfaceCoreExhaustion
open OriginalCleanCoreGeometry OriginalCleanCorePL OriginalEndSurfaceSelection
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

theorem old_space_subset_filled_coordinates (C:EndSurfaceCore O hO p) :
    C.complex.space⊆coordinates C := fun x hx=>core_in_filled C ⟨x,hx,rfl⟩

theorem oldSurface_subset_old_space (C:EndSurfaceCore O hO p) (i:Index O) :
    (oldSurface C i).space⊆C.complex.space :=
  (ActualCoreComponents.component_subset _ _).trans (boundaryComplex_space_subset 3 C.complex)

def coordinateCore {C:EndSurfaceCore O hO p} (R:FilledPL C) :
    ExteriorSaturationGoal.CoreIn ((coordinateChart p) ⁻¹' O) where
  complex:=R.complex
  finite_faces:=R.finite_faces
  manifold:=R.manifold
  connected:=R.connected
  inside:=fun _ hx=>filled_inside C (R.space_eq.subset hx)

theorem filled_exterior_saturated {C:EndSurfaceCore O hO p} (R:FilledPL C) :
    ExteriorSaturationGoal.ExteriorSaturated (coordinateCore R) := by
  intro hd
  obtain ⟨d⟩:=hd
  let i:=R.boundaryEquiv.symm d.component
  have hs:(connectedComponentComplex (boundaryComplex 3 R.complex) d.component).space=
      (oldSurface C i).space:=by
    simpa only [i,Equiv.apply_symm_apply] using R.boundary_eq i
  obtain ⟨hr,he⟩:=MixedCoreDiskGeometry.essential_rim_transport hs d.rim d.essential
  apply C.saturated
  refine ⟨{
    disk := d.disk
    parametrization := d.parametrization
    component := surfaceIndex C i
    homeomorph := d.homeomorph
    intersection := ?_
    rim := hr
    essential := he
    inside := d.inside }⟩
  apply Subset.antisymm
  · rintro x ⟨hxD,hxC⟩
    exact d.intersection.subset ⟨hxD,R.space_eq.symm.subset (old_space_subset_filled_coordinates C hxC)⟩
  · intro x hx
    exact ⟨(d.intersection.symm.subset hx).1,oldSurface_subset_old_space C i (hr hx)⟩

def asEndCore {C:EndSurfaceCore O hO p} (R:FilledPL C) (hp:p∉O) : EndSurfaceCore O hO p where
  complex:=R.complex
  finite_faces:=R.finite_faces
  manifold:=R.manifold
  connected:=R.connected
  inside:=(original_carrier R hp).subset.trans (filled_inside C)
  contains_separator:=C.contains_separator.trans
    ((core_in_filled C).trans (original_carrier R hp).symm.subset)
  saturated:=filled_exterior_saturated R

theorem asEndCore_carrier {C:EndSurfaceCore O hO p} (R:FilledPL C) (hp:p∉O) :
    (asEndCore R hp).carrier=filled C := original_carrier R hp

theorem asEndCore_surface {C:EndSurfaceCore O hO p} (R:FilledPL C) (hp:p∉O) (i:Index O) :
    surface (asEndCore R hp) i=surface C i := by
  rw [←surface_ambient_region_frontier,asEndCore_carrier,retained_region_exact,
    surface_ambient_region_frontier]

theorem asEndCore_surfaceIndex_bijective {C:EndSurfaceCore O hO p} (R:FilledPL C) (hp:p∉O) :
    Function.Bijective (surfaceIndex (asEndCore R hp)) := by
  letI:=actualComplementFinite O hO
  refine ⟨surfaceIndex_injective _,?_⟩
  intro j
  let i:=R.boundaryEquiv.symm j
  refine ⟨i,?_⟩
  have hj:boundaryCarrier R.complex (coordinateChart p) j=surface C i:=by
    change coordinateChart p '' (connectedComponentComplex (boundaryComplex 3 R.complex) j).space=
      coordinateChart p '' (oldSurface C i).space
    congr 1
    simpa only [i,Equiv.apply_symm_apply] using R.boundary_eq i
  have hf:frontier (OriginalFiniteTails.region O (asEndCore R hp).carrier i)=
      boundaryCarrier R.complex (coordinateChart p) j:=by
    rw [asEndCore_carrier,retained_region_exact,surface_ambient_region_frontier,hj]
  exact (selectBoundary_eq_of_frontier O R.complex R.manifold (by simp [R3Coordinates]) R.connected
    (coordinateChart p) (coordinateChart_open p) (asEndCore R hp).inside i j hf).symm

end RauzyN4.OriginalCleanCoreSaturation
