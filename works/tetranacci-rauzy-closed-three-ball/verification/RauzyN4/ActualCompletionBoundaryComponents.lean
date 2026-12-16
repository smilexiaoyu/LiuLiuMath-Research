import RauzyN4.FrozenCompletionBoundaryDecompositionGoal
import RauzyN4.ActualCompletionBoundarySurface

/-! Canonical finite decomposition of the literal added boundary, using its
actual connected-component quotient. No component is discarded or invented. -/
noncomputable section
open Set Topology
open scoped Manifold
namespace RauzyN4.ActualCompletionBoundaryComponents
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal ActualCompletionBoundaryAtlas
open ActualCompletionBoundarySurface
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {X : Type} [TopologicalSpace X] (c : Completion X)

theorem componentSet_nonempty (i : ComponentIndex c) : (componentSet c i).Nonempty := by
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe i
  exact ⟨x,hx⟩

theorem componentSet_connected (i : ComponentIndex c) : IsConnected (componentSet c i) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  change IsConnected ((ConnectedComponents.mk : ActualBoundary c → _) ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

theorem componentSet_clopen (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c) :
    IsClopen (componentSet c i) := by
  letI := boundary_locallyPathConnected c bc
  exact (isClopen_discrete ({i} : Set (ComponentIndex c))).preimage
    ConnectedComponents.continuous_coe

theorem componentSet_compact (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c) :
    IsCompact (componentSet c i) := by
  letI := boundary_compact c
  exact (componentSet_clopen c bc i).isClosed.isCompact

theorem componentImage_compact (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c) :
    IsCompact (componentImage c i) :=
  (componentSet_compact c bc i).image continuous_subtype_val

theorem componentImage_connected (i : ComponentIndex c) : IsConnected (componentImage c i) :=
  (componentSet_connected c i).image _ continuous_subtype_val.continuousOn

theorem componentImages_disjoint :
    Pairwise (fun i j => Disjoint (componentImage c i) (componentImage c j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx,rfl⟩ ⟨z,hz,hzx⟩
  have hzx' : z = x := Subtype.ext hzx
  subst z
  exact hij (hx.symm.trans hz)

theorem componentImages_cover : (⋃ i, componentImage c i) = c.coreᶜ := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    exact x.property
  · intro hy
    let x : ActualBoundary c := ⟨y,hy⟩
    exact Set.mem_iUnion.mpr ⟨ConnectedComponents.mk x,x,rfl,rfl⟩

/-- Every component receives its atlas by restriction to its proved OPEN
component subset of the already produced boundary surface. -/
def componentAtlas (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c) :
    ChartedSpace Plane2 ↥(componentSet c i) := by
  letI := boundaryAtlas c bc
  let V : TopologicalSpace.Opens (ActualBoundary c) :=
    ⟨componentSet c i,(componentSet_clopen c bc i).isOpen⟩
  exact {
    atlas := Set.range (fun x : ↥(componentSet c i) =>
      (chartAt Plane2 x.val).subtypeRestr (s := V) ⟨x⟩)
    chartAt x := (chartAt Plane2 x.val).subtypeRestr (s := V) ⟨x⟩
    mem_chart_source x := by
      simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage]
        using mem_chart_source Plane2 x.val
    chart_mem_atlas x := ⟨x,rfl⟩ }

theorem component_surface (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c) :
    letI := componentAtlas c bc i
    IsManifold (𝓡 2) 0 ↥(componentSet c i) ∧
    CompactSpace ↥(componentSet c i) ∧
    SecondCountableTopology ↥(componentSet c i) ∧
    PathConnectedSpace ↥(componentSet c i) := by
  letI := componentAtlas c bc i
  letI : CompactSpace ↥(componentSet c i) :=
    isCompact_iff_compactSpace.mp (componentSet_compact c bc i)
  letI : SecondCountableTopology ↥(componentSet c i) :=
    ChartedSpace.secondCountable_of_sigmaCompact Plane2 ↥(componentSet c i)
  letI : LocallyPathConnectedSpace ↥(componentSet c i) :=
    ChartedSpace.locallyPathConnectedSpace Plane2 ↥(componentSet c i)
  letI : ConnectedSpace ↥(componentSet c i) :=
    isConnected_iff_connectedSpace.mp (componentSet_connected c i)
  letI : PathConnectedSpace ↥(componentSet c i) :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

/-- The component inclusion into the ORIGINAL completion is a closed embedding. -/
theorem component_inclusion_closedEmbedding (bc : BoundaryCharts halfInterior c)
    (i : ComponentIndex c) :
    IsClosedEmbedding (fun x : ↥(componentSet c i) => (x.val : c.Carrier)) := by
  apply IsClosedEmbedding.comp
    c.open_embedding.isOpen_range.isClosed_compl.isClosedEmbedding_subtypeVal
    (componentSet_clopen c bc i).isClosed.isClosedEmbedding_subtypeVal

theorem original_frozen_goal : FrozenBoundaryDecompositionGoal := by
  intro X _ c bc
  refine ⟨boundary_components_finite c bc,componentImages_cover c,
    componentImages_disjoint c,?_,?_⟩
  · intro i
    exact ⟨componentImage_compact c bc i,componentImage_connected c i⟩
  · intro i
    exact ⟨componentAtlas c bc i,component_surface c bc i⟩

end RauzyN4.ActualCompletionBoundaryComponents
