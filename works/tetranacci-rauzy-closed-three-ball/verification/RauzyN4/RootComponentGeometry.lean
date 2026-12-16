import RauzyN4.ActualComponentRemainder
import RauzyN4.RelativeBoundaryProtection
import RauzyN4.RetainedComponentFillings
import RauzyN4.ActualBoundaryComplexity

/-!
Geometry of the SAME selected component of a genuine interior cut.
The component index is supplied by the actual root-factor construction;
there is no second choice of a root component.  All compact PL structure,
the root germ, strict complexity drop and inherited sphere fillings are
proved from the actual cut geometry.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RootComponentGeometry

open MixedCoreGoal RelativeInnerCoreGoal ActualBoundaryComplexityGoal
open BoundaryDeletionRetention RetainedChartFillings

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

section Components
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- This is the literal chosen component, with its existing finite PL
manifold structure. -/
def selectedCore (T : MultiCoreIn U) (a : ConnectedComponents T.carrier) : MultiCoreIn U where
  complex := connectedComponentComplex T.complex a
  finite_faces := connectedComponentComplex_faces_finite T.complex a
  manifold := T.manifold.connectedComponentComplex a
  inside := (ActualCoreComponents.component_subset T.complex a).trans T.inside

theorem selectedCore_connected (T : MultiCoreIn U) (a : ConnectedComponents T.carrier) :
    IsConnected (selectedCore T a).carrier :=
  isConnected_connectedComponentComplex_space T.complex a

theorem selectedCore_subset (T : MultiCoreIn U) (a : ConnectedComponents T.carrier) :
    (selectedCore T a).carrier ⊆ T.carrier :=
  ActualCoreComponents.component_subset T.complex a

/-- The other actual components are a closed polyhedron.  Their
complement gives a neighbourhood of the whole selected component. -/
theorem selectedCore_germ_and_cost (T : MultiCoreIn U)
    (a : ConnectedComponents T.carrier) :
    cost (selectedCore T a) ≤ cost T ∧
      ∃ V : Set E, IsOpen V ∧ (selectedCore T a).carrier ⊆ V ∧
        (selectedCore T a).carrier ∩ V = T.carrier ∩ V := by
  letI : Finite (connectedComponentComplex T.complex a).faces :=
    (connectedComponentComplex_faces_finite T.complex a).to_subtype
  obtain ⟨B, hBfin, hB, hBspace, hcover, hdis, _hBboundary, _hboundaryOld, _he⟩ :=
    ActualComponentRemainder.exists_actual_remainder T.complex T.manifold a
  letI : Finite B.faces := hBfin.to_subtype
  have hcost := ActualComponentRemainder.remainder_cost T.complex B T.manifold a hB hBspace
  constructor
  · change ActualBoundaryComplexityGoal.boundaryComplexity
      (connectedComponentComplex T.complex a) ≤
        ActualBoundaryComplexityGoal.boundaryComplexity T.complex
    rw [hcost]
    exact Nat.le_add_right _ _
  · refine ⟨B.spaceᶜ, (isPolyhedron_space B).isClosed.isOpen_compl,
      fun x hx => disjoint_left.mp hdis hx, ?_⟩
    apply Subset.antisymm
    · exact inter_subset_inter_left _ (selectedCore_subset T a)
    · rintro x ⟨hx, hxB⟩
      exact ⟨(hcover.subset hx).resolve_right hxB, hxB⟩

/-- Protection is retained on the caller's selected root component. -/
theorem selected_component_geometry (hdim : Module.finrank ℝ E = 3)
    (S : Set E) (T : MultiCoreIn U) (a : ConnectedComponents T.carrier)
    (hP : Protected S T) (hSa : S ⊆ (selectedCore T a).carrier) :
    IsConnected (selectedCore T a).carrier ∧
      (selectedCore T a).carrier ⊆ T.carrier ∧
      Protected S (selectedCore T a) ∧ cost (selectedCore T a) ≤ cost T ∧
      ∃ V : Set E, IsOpen V ∧ S ⊆ V ∧
        (selectedCore T a).carrier ∩ V = T.carrier ∩ V := by
  obtain ⟨hcost, V, hV, hAV, hg⟩ := selectedCore_germ_and_cost T a
  have hSV := hSa.trans hAV
  refine ⟨selectedCore_connected T a, selectedCore_subset T a, ?_,
    hcost, V, hV, hSV, hg⟩
  exact RelativeBoundaryProtection.protected_of_shrinking_germ
    T (selectedCore T a) hdim S hP (selectedCore_subset T a) V hV hSV hg

end Components

section ActualCut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}
  (C : MultiCoreIn U) {D : Set E} {r : (Fin 3 → ℝ) → E}
  (d : InteriorCompressionGoal.ActualInteriorCompressionData C.complex D U r)

/-- The whole literal cut before selecting the root component. -/
def cutCore : MultiCoreIn U where
  complex := d.cut
  finite_faces := d.finite_faces
  manifold := d.manifold
  inside := d.cut_in_open

theorem cutCore_germ (S : Set E) (hSB : Disjoint S d.ball) :
    ∃ V : Set E, IsOpen V ∧ S ⊆ V ∧
      (cutCore C d).carrier ∩ V = C.carrier ∩ V := by
  refine ⟨d.ballᶜ, d.ball_isPLBall.isPolyhedron.isClosed.isOpen_compl,
    fun x hx => disjoint_left.mp hSB hx, ?_⟩
  apply Subset.antisymm
  · exact inter_subset_inter_left _ d.cut_in_core
  · rintro x ⟨hx, hxb⟩
    exact ⟨(d.restoration.symm.subset hx).resolve_right hxb, hxb⟩

/-- The actual deleted ball meets the old boundary, so each old filling
whose sphere remains in the cut stays inside that same cut. -/
theorem cutCore_retains (hdim : Module.finrank ℝ E = 3)
    (hmeet : (d.ball ∩ frontier C.carrier).Nonempty) :
    Retains C.carrier (cutCore C d).carrier := by
  apply deletion_retains
  refine ⟨d.ball, d.ball_isPLBall.isConnected,
    d.ball_isPLBall.closure_interior_of_finrank hdim,
    d.ball_in_core, d.cut_in_core, ?_, ?_, hmeet⟩
  · rintro x ⟨hx, hxb⟩
    exact (d.restoration.symm.subset hx).resolve_right hxb
  · have hh : d.cut.space ⊆ closure d.ballᶜ := by
      rw [d.cut_eq]
      exact closure_mono (fun _ hz => hz.2)
    rwa [closure_compl] at hh

/-- Essentiality pays the strict decrease on the whole cut; selecting
its root component can only decrease the same boundary complexity. -/
theorem selected_cut_cost_strict (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
    (hnon : ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic)
    (a : ConnectedComponents d.cut.space) :
    cost (selectedCore (cutCore C d) a) < cost C := by
  have hle := (selectedCore_germ_and_cost (cutCore C d) a).1
  have hlt := ActualBoundaryComplexity.actual_boundary_complexity_strict
    C.complex C.manifold hdim D U r d c hboundary hnon
  exact lt_of_le_of_lt hle hlt

theorem selected_cut_protected_germ (hdim : Module.finrank ℝ E = 3)
    (S : Set E) (hP : Protected S C) (hSB : Disjoint S d.ball)
    (a : ConnectedComponents d.cut.space)
    (hSa : S ⊆ (connectedComponentComplex d.cut a).space) :
    Protected S (selectedCore (cutCore C d) a) ∧
      ∃ V : Set E, IsOpen V ∧ S ⊆ V ∧
        (selectedCore (cutCore C d) a).carrier ∩ V = C.carrier ∩ V := by
  obtain ⟨V, hV, hSV, hgV⟩ := cutCore_germ C d S hSB
  have hcutP := RelativeBoundaryProtection.protected_of_shrinking_germ
    C (cutCore C d) hdim S hP d.cut_in_core V hV hSV hgV
  obtain ⟨_, _, hP', _, W, hW, hSW, hgW⟩ :=
    selected_component_geometry hdim S (cutCore C d) a hcutP hSa
  refine ⟨hP', V ∩ W, hV.inter hW, subset_inter hSV hSW, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxV, hxW⟩
    exact ⟨(hgV.subset ⟨(hgW.subset ⟨hx, hxW⟩).1, hxV⟩).1, hxV, hxW⟩
  · rintro ⟨hx, hxV, hxW⟩
    exact ⟨(hgW.symm.subset ⟨(hgV.symm.subset ⟨hx, hxV⟩).1, hxW⟩).1,
      hxV, hxW⟩

end ActualCut

section SphereFillings
open SphericalCoreDomains OriginalPLSurfaceCore
local instance : DecidableEq R3Coordinates := Classical.decEq _
variable {U : Set R3Coordinates}

theorem selectedCore_sphere_filling (p : SphereThree) (T : MultiCoreIn U)
    (hfill : ChartSphereFilling p T.carrier) (a : ConnectedComponents T.carrier) :
    ChartSphereFilling p (selectedCore T a).carrier :=
  RetainedComponentFillings.component_sphere_filling p T.complex hfill a

/-- The same original ball is inherited first by the whole actual cut,
then by the selected component containing its sphere. -/
theorem selected_cut_sphere_filling (p : SphereThree) (C : MultiCoreIn U)
    {D : Set R3Coordinates} {r : (Fin 3 → ℝ) → R3Coordinates}
    (d : InteriorCompressionGoal.ActualInteriorCompressionData C.complex D U r)
    (hDfront : D ∩ frontier C.carrier = r '' stdSimplexBoundary 2)
    (hfill : ChartSphereFilling p C.carrier)
    (a : ConnectedComponents d.cut.space) :
    ChartSphereFilling p (selectedCore (cutCore C d) a).carrier := by
  obtain ⟨x, hx⟩ := MixedCoreDiskGeometry.rim_nonempty r
  have hmeet : (d.ball ∩ frontier C.carrier).Nonempty :=
    ⟨x, d.disk_in_ball ((hDfront.symm.subset hx).1), (hDfront.symm.subset hx).2⟩
  exact selectedCore_sphere_filling p (cutCore C d)
    (chart_filling_of_retained p (cutCore_retains C d (by simp [R3Coordinates]) hmeet) hfill) a

end SphereFillings
end RauzyN4.RootComponentGeometry
