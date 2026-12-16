import RauzyN4.OriginalSelectedEndNesting
import RauzyN4.OriginalEndSurfaceGeometry
import RauzyN4.FrozenEndSurfaceGeometryGoal

/-! Original end labels are realized by a cofinal nested sequence of actual
finite connected PL 3-cores, with exact closed-surface inner frontiers and
original exterior pi1 injections. Product ends and TerminalCompletion are
not asserted; finite-core collars are not collars at infinity. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEndSurfaceCertified
open OrdinaryPLCore SphericalCoreDomains R148ActualSphereCompactification
open OriginalComplementComponents OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalIncompressibleEndSurfaces OriginalBoundaryCavityClassification EndSurfaceGeometryGoal
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

/-- Independently frozen target consumed with no additional premise. -/
theorem original_frozen_surface_goal : FrozenEndSurfaceGeometry := by
  intro O hO p hp
  let C:=sequence O hO p hp
  refine ⟨fun n=>(C n).complex,fun n=>(C n).finite_faces,
    fun n=>⟨(C n).manifold,(C n).connected⟩,fun n=>(C n).inside,
    sequence_nested O hO p hp,sequence_covers O hO p hp,sequence_compact_cofinal O hO p hp,
    fun n=>surfaceIndex (C n),fun n=>surfaceIndex_injective (C n),
    fun m n hmn i j=>different_stages_surfaces_disjoint O hO p hp hmn i j,?_⟩
  intro n i
  let B:=boundaryComplex 3 (C n).complex
  letI:Finite B.faces:=(boundaryComplex_faces_finite 3 (C n).complex).to_subtype
  exact ⟨(isCombinatorialManifold_boundaryComplex (C n).complex (C n).manifold).connectedComponentComplex _,
    isConnected_connectedComponentComplex_space B _,
    surface_ambient_region_frontier (C n) i,surface_inner_frontier (C n) i,
    originalSurfaceSubset (C n) i,fun x=>selected_original_surface_pi1_injective (C n) hp i x⟩

theorem original_boundary_cavity_dichotomy (O:Set SphereThree) (hO:ControlledDomain O)
    (p:SphereThree) (C:EndSurfaceCore O hO p)
    (j:ConnectedComponents (boundaryComplex 3 C.complex).space) :
    ∃x:SphereThree,x∉C.carrier ∧
      frontier (connectedComponentIn C.carrierᶜ x)=OriginalEndSurfaceSelection.boundaryCarrier C.complex (coordinateChart p) j ∧
      (j∈range (surfaceIndex C) ↔ ¬ closure (connectedComponentIn C.carrierᶜ x)⊆O) ∧
      (j∉range (surfaceIndex C) → IsCompact (closure (connectedComponentIn C.carrierᶜ x)) ∧
        closure (connectedComponentIn C.carrierᶜ x)⊆O) :=
  every_boundary_selected_or_compact_cavity C j

/-- A literal original n4 component produces the entire family, in its
original spherical image. No caller-provided terminal, core or collar. -/
theorem actual_n4_component_surface_exhaustion
    (q:ℕ) (A:Finset GlobalPairEmbedding.GCell) (hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane) (hx:x∈interior (GlobalSafeRemainder.carrier A)) :
    let O:=planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃ C:ℕ → EndSurfaceCore O hO infinity,
      (∀n,(C n).carrier⊆interior (C (n+1)).carrier) ∧
      (⋃n,(C n).carrier)=O ∧
      (∀Q:Set SphereThree,IsCompact Q → Q⊆O → ∃n,Q⊆interior (C n).carrier) ∧
      ∀n (i:Index O) (b:surface (C n) i),
        Function.Injective (FundamentalGroup.map (originalSurfaceInclusion (C n) i) b) := by
  let O:=planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
  let hO:=actual_component_controlled q A hA x hx
  have hp:infinity∉O:=by
    rintro ⟨y,hy,he⟩
    exact planeToSphere_ne_infinity y he
  exact ⟨sequence O hO infinity hp,sequence_nested O hO infinity hp,
    sequence_covers O hO infinity hp,sequence_compact_cofinal O hO infinity hp,
    fun n i b=>selected_original_surface_pi1_injective (sequence O hO infinity hp n) hp i b⟩

/-- The old remaining completion target is kept unchanged and explicit. -/
theorem inherited_M1_of_actual_completion (h:CapTreeCompletion.TerminalCompletion) :
    EndImageFillingGoal.OriginalTwoSidedM1 :=
  ActualClosedSurfaceGroups.original_M1_of_terminal_completion h

/-- Actual later surfaces and their whole closed branches lie strictly
outward in the SAME previously selected tail. This is not genus stability. -/
theorem original_same_end_strict_outward_nesting
    (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)
    (m n:ℕ) (hmn:m<n) (i:Index O) :
    closedEndBranch (sequence O hO p hp n) i⊆
      OriginalFiniteTails.tail O (sequence O hO p hp m).carrier i :=
  OriginalSelectedEndNesting.original_later_stage_branch_strictly_outward O hO p hp m n hmn i

end RauzyN4.OriginalEndSurfaceCertified
