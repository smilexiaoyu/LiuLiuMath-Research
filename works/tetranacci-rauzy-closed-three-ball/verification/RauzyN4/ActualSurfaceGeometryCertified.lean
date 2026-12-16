import N4SurfacePort.ClassificationOfSurfaces.Triangulation
import RauzyN4.FrozenActualSurfaceGeometryGoal
import RauzyN4.ActualSurfaceHalfAtlasBoundary
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
import N4SurfacePort.ClassificationOfSurfaces.GeometricTriangulationRealization
import RauzyN4.GlobalComplementULC

/- BEGIN EXACT PART ActualSurfaceTriangulation -/

/-! Native original-object production from C0 charts to a finite geometric
triangulation. The vertex set and triangle family are outputs, not hypotheses.
The underlying surface, topology, original point, and induced pi1 map are kept. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSurfaceTriangulation
open CompletionBoundarySurfaceGoal CompletionGluing CompletionBoundaryCharts
open CompletionBoundaryDecompositionGoal ActualCompletionBoundaryComponents
open ActualSurfaceGeometryGoal
open LeanEval.Topology.ClassificationOfSurfaces
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

section Surface
variable (S : Type*) [TopologicalSpace S] [T2Space S]
  [ChartedSpace Plane2 S] [CompactSpace S] [ConnectedSpace S]

/-- The actual finite geometric complex is internally produced. -/
def triangulation : GeometricTriangulation S := by
  letI := ActualSurfaceHalfAtlas.halfAtlas S
  exact compactEvalSurfaceGeometricTriangulation S

theorem faces_have_three_vertices :
    ∀ t ∈ (triangulation S).faces, t.card = 3 :=
  (triangulation S).faces_card

theorem faces_nonempty : (triangulation S).faces.Nonempty :=
  (triangulation S).faces_nonempty

theorem finite_surface_incidence : (triangulation S).SurfaceIncidence := by
  letI := ActualSurfaceHalfAtlas.halfAtlas S
  exact compact_eval_surface_geometricTriangulation_surfaceIncidence S

/-- The full actual space, not just a homology or incidence model. -/
def realizationHomeomorph : (triangulation S).realization ≃ₜ S :=
  (triangulation S).homeo

theorem original_point_roundtrip (s : S) :
    realizationHomeomorph S ((realizationHomeomorph S).symm s) = s :=
  (realizationHomeomorph S).apply_symm_apply s

/-- The based map is induced by exactly the geometric realization homeomorphism. -/
def basedGroupEquiv (s : S) :
    FundamentalGroup (triangulation S).realization ((realizationHomeomorph S).symm s)
      ≃* FundamentalGroup S s :=
  fundamentalGroupMulEquivOfHomotopyEquiv (realizationHomeomorph S).toHomotopyEquiv
    ((realizationHomeomorph S).symm s) s (original_point_roundtrip S s)

theorem basedGroupEquiv_is_original_map (s : S) :
    (basedGroupEquiv S s).toMonoidHom =
      FundamentalGroup.mapOfEq (realizationHomeomorph S : C(_, _))
        (original_point_roundtrip S s) := rfl

end Surface

theorem original_frozen_goal : FrozenActualC0Triangulation := by
  intro S _ _ _ _ _
  exact nonempty_geometricTriangulation_iff_explicit.mp ⟨triangulation S⟩

section Completion
variable {X : Type} [TopologicalSpace X] (c : Completion X)
  (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)

/-- Construct triangles for every literal component of the given completion. -/
def componentTriangulation : GeometricTriangulation ↥(componentSet c i) := by
  letI := componentAtlas c bc i
  have h := component_surface c bc i
  letI := h.1
  letI := h.2.1
  letI := h.2.2.1
  letI := h.2.2.2
  exact triangulation ↥(componentSet c i)

def componentHomeomorph : (componentTriangulation c bc i).realization ≃ₜ
    ↥(componentSet c i) := (componentTriangulation c bc i).homeo

/-- Exact original point in the original compactification carrier. -/
theorem component_original_point (s : ↥(componentSet c i)) :
    (((componentHomeomorph c bc i) ((componentHomeomorph c bc i).symm s)).val : c.Carrier)
      = (s.val : c.Carrier) := by
  rw [Homeomorph.apply_symm_apply]

def componentBasedGroupEquiv (s : ↥(componentSet c i)) :
    FundamentalGroup (componentTriangulation c bc i).realization
      ((componentHomeomorph c bc i).symm s) ≃* FundamentalGroup ↥(componentSet c i) s :=
  fundamentalGroupMulEquivOfHomotopyEquiv (componentHomeomorph c bc i).toHomotopyEquiv
    ((componentHomeomorph c bc i).symm s) s ((componentHomeomorph c bc i).apply_symm_apply s)

theorem componentBasedGroupEquiv_is_original_map (s : ↥(componentSet c i)) :
    (componentBasedGroupEquiv c bc i s).toMonoidHom =
      FundamentalGroup.mapOfEq (componentHomeomorph c bc i : C(_, _))
        ((componentHomeomorph c bc i).apply_symm_apply s) := rfl

end Completion

theorem completion_frozen_goal : FrozenActualCompletionComponentTriangulation := by
  intro X _ c bc i
  exact nonempty_geometricTriangulation_iff_explicit.mp ⟨componentTriangulation c bc i⟩

end RauzyN4.ActualSurfaceTriangulation
end -- close original file-level noncomputable section
/- END EXACT PART ActualSurfaceTriangulation -/

/- BEGIN EXACT PART ActualSurfacePolygonModel -/

/-! The actual C0 surface becomes a finite cyclic POLYGONAL REALIZATION with
its genuine quotient topology. This is not yet the standard pi1 word theorem.
No caller supplies triangles, polygon words, homeomorphisms, or surface models. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSurfacePolygonModel
open CompletionBoundarySurfaceGoal CompletionGluing CompletionBoundaryCharts
open CompletionBoundaryDecompositionGoal ActualCompletionBoundaryComponents
open LeanEval.Topology.ClassificationOfSurfaces
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

section Surface
variable (S : Type*) [TopologicalSpace S] [T2Space S]
  [ChartedSpace Plane2 S] [CompactSpace S] [ConnectedSpace S]

/-- Enumerate the actual produced geometric faces, preserving cyclic words. -/
def presentation : FiniteCyclicPresentation :=
  (ActualSurfaceTriangulation.triangulation S).toFiniteCyclicPresentation

theorem presentation_valid : (presentation S).IsSurfaceValid := by
  letI := ActualSurfaceHalfAtlas.halfAtlas S
  exact compact_eval_surface_finiteCyclicPresentation_isSurfaceValid S

theorem presentation_connected : (presentation S).IsConnected := by
  letI := ActualSurfaceHalfAtlas.halfAtlas S
  exact compact_eval_surface_finiteCyclicPresentation_isConnected S

abbrev Realization := (presentation S).PolygonalRealization (presentation_valid S)

/-- A homeomorphism to the SAME original surface, not just a nerve comparison. -/
def originalHomeomorph : Realization S ≃ₜ S := by
  letI := ActualSurfaceHalfAtlas.halfAtlas S
  exact Classical.choice (compact_eval_surface_polygonalRealization_homeomorphic_surface S)

theorem original_point_roundtrip (s : S) :
    originalHomeomorph S ((originalHomeomorph S).symm s) = s :=
  (originalHomeomorph S).apply_symm_apply s

def basedGroupEquiv (s : S) :
    FundamentalGroup (Realization S) ((originalHomeomorph S).symm s)
      ≃* FundamentalGroup S s :=
  fundamentalGroupMulEquivOfHomotopyEquiv (originalHomeomorph S).toHomotopyEquiv
    ((originalHomeomorph S).symm s) s (original_point_roundtrip S s)

theorem basedGroupEquiv_is_original_map (s : S) :
    (basedGroupEquiv S s).toMonoidHom =
      FundamentalGroup.mapOfEq (originalHomeomorph S : C(_, _))
        (original_point_roundtrip S s) := rfl

/-- Fully expanded existence: finite VALID CONNECTED words and a faithful
polygonal quotient of the actual surface are now outputs. -/
theorem exists_faithful_finite_polygon_model :
    ∃ (P : FiniteCyclicPresentation) (hv : P.IsSurfaceValid),
      P.IsConnected ∧ Nonempty (P.PolygonalRealization hv ≃ₜ S) :=
  ⟨presentation S,presentation_valid S,presentation_connected S,⟨originalHomeomorph S⟩⟩

end Surface

section Completion
variable {X : Type} [TopologicalSpace X] (c : Completion X)
  (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)

include bc

/-- Quantifies over EVERY actual completion component. Completion existence
remains an explicit separate obligation. -/
theorem actual_component_finite_polygon_model :
    ∃ (P : FiniteCyclicPresentation) (hv : P.IsSurfaceValid),
      P.IsConnected ∧ Nonempty (P.PolygonalRealization hv ≃ₜ ↥(componentSet c i)) := by
  letI := componentAtlas c bc i
  have h := component_surface c bc i
  letI := h.1
  letI := h.2.1
  letI := h.2.2.1
  letI := h.2.2.2
  exact exists_faithful_finite_polygon_model ↥(componentSet c i)

/-- Based theorem with the original point and exactly its induced map; it
cannot be satisfied by an unrelated abstract group isomorphism. -/
theorem actual_component_based_polygon_model (s : ↥(componentSet c i)) :
    ∃ (P : FiniteCyclicPresentation) (hv : P.IsSurfaceValid)
      (e : P.PolygonalRealization hv ≃ₜ ↥(componentSet c i)),
      P.IsConnected ∧
      ∃ g : FundamentalGroup (P.PolygonalRealization hv) (e.symm s) ≃*
        FundamentalGroup ↥(componentSet c i) s,
        g.toMonoidHom = FundamentalGroup.mapOfEq (e : C(_, _)) (e.apply_symm_apply s) := by
  obtain ⟨P,hv,hc,⟨e⟩⟩ := actual_component_finite_polygon_model c bc i
  let g := fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv (e.symm s) s
    (e.apply_symm_apply s)
  exact ⟨P,hv,e,hc,g,rfl⟩

end Completion
end RauzyN4.ActualSurfacePolygonModel
end -- close original file-level noncomputable section
/- END EXACT PART ActualSurfacePolygonModel -/

/- BEGIN EXACT PART ActualFinitePolygonGroupReduction -/

/-! A finite-data remaining target. Actual C0 surfaces are no longer supplied
as caller-generated triangulations: the producer constructs their faithful
finite polygon models. The finite polygon pi1 theorem remains UNPROVED. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
namespace RauzyN4.ActualFinitePolygonGroupReduction
open LeanEval.Topology.ClassificationOfSurfaces
open EndImageFillingGoal OriginalM1TwoObligationsGoal
open CompletionBoundarySurfaceGoal GlobalComplementULCGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Only a natural edge count and a finite list of finite signed words occur
in the indexing data. Its literal quotient topology is retained. The statement
covers all subgroups, not merely finitely generated subgroups. -/
def FinitePolygonGroupPrinciple : Prop :=
  ∀ (P : FiniteCyclicPresentation) (hv : P.IsSurfaceValid),
    P.IsConnected → ∀ s : P.PolygonalRealization hv,
      NoPerfectSubgroups (FundamentalGroup (P.PolygonalRealization hv) s)

/-- The geometric transfer is now proved without a supplied finite model. -/
theorem actual_closed_surface_group_of_finite_polygons
    (hfinite : FinitePolygonGroupPrinciple) : ClosedSurfaceGroupPrinciple := by
  intro S _ _ _ _ _ _ _ s
  let e := ActualSurfacePolygonModel.basedGroupEquiv S s
  have hmodel := hfinite (ActualSurfacePolygonModel.presentation S)
    (ActualSurfacePolygonModel.presentation_valid S)
    (ActualSurfacePolygonModel.presentation_connected S)
    ((ActualSurfacePolygonModel.originalHomeomorph S).symm s)
  exact FreeKernelPerfectExclusion.noPerfect_of_injective e.symm.toMonoidHom
    e.symm.injective hmodel

/-- Exact original M1; compactification and the finite-data group theorem
remain explicit mathematical inputs, never asserted by a definition. -/
theorem original_M1_of_terminal_and_finite_polygons
    (ht : CapTreeCompletion.TerminalCompletion)
    (hfinite : FinitePolygonGroupPrinciple) : OriginalTwoSidedM1 :=
  OriginalM1TwoObligations.original_frozen_goal ht
    (actual_closed_surface_group_of_finite_polygons hfinite)

/-- The accepted original complement criterion is reused unchanged. -/
theorem original_global_circle_filling_of_terminal_and_finite_polygons
    (ht : CapTreeCompletion.TerminalCompletion)
    (hfinite : FinitePolygonGroupPrinciple) : OriginalComplementOneULC :=
  GlobalComplementULC.original_complement_of_two_obligations ht
    (actual_closed_surface_group_of_finite_polygons hfinite)

end RauzyN4.ActualFinitePolygonGroupReduction
end -- close original file-level noncomputable section
/- END EXACT PART ActualFinitePolygonGroupReduction -/
