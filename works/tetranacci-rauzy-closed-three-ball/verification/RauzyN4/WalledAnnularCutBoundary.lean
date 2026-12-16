import RauzyN4.WalledAnnularCut

/-!
The two new late circles are two distinct actual boundary components
of the same successor.  This supplies the next proper arc between
different components; it is stronger than merely nonempty boundary.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledAnnularCut

open WalledAnnularCutTopology ActualCurveCutBoundaryInjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : DecidableEq E3 := Classical.decEq _

variable {D : WalledSurfaceCobordism.Data} {U : Set E3}
  {f : (Fin 3 → ℝ) × ℝ → E3}
  {C : RelativeAnnulusCutCore.Data D.carrier (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {P : ActualCenteredAnnulusProduct.Data S}

namespace Node

/-- Both selected components are identified with the literal new
quarter-level circles, rather than with unspecified boundary points. -/
theorem late_two_boundary_components (T : Node P) :
    ∃ c₀ c₁ : ConnectedComponents (boundaryComplex 2 T.child.late).space,
      c₀ ≠ c₁ ∧
      (connectedComponentComplex (boundaryComplex 2 T.child.late) c₀).space =
        endCircle (A := CircleComplex) (f := P.lateParameter) false ∧
      (connectedComponentComplex (boundaryComplex 2 T.child.late) c₁).space =
        endCircle (A := CircleComplex) (f := P.lateParameter) true := by
  letI : Finite CircleComplex.faces := circle_finite.to_subtype
  letI : Finite T.child.late.faces := T.child.finite_late.to_subtype
  have h₀ : IsPLSphere 1 (endCircle (A := CircleComplex) (f := P.lateParameter) false) :=
    end_circle (late_product (P := P)) circle_sphere false
  have h₁ : IsPLSphere 1 (endCircle (A := CircleComplex) (f := P.lateParameter) true) :=
    end_circle (late_product (P := P)) circle_sphere true
  have h₀bd : endCircle (A := CircleComplex) (f := P.lateParameter) false ⊆
      (boundaryComplex 2 T.child.late).space :=
    ActualCurveCutBoundaryInjection.end_boundary T.topology.lateTopology false
  have h₁bd : endCircle (A := CircleComplex) (f := P.lateParameter) true ⊆
      (boundaryComplex 2 T.child.late).space :=
    ActualCurveCutBoundaryInjection.end_boundary T.topology.lateTopology true
  have hdis : Disjoint (endCircle (A := CircleComplex) (f := P.lateParameter) false)
      (endCircle (A := CircleComplex) (f := P.lateParameter) true) :=
    end_disjoint (late_product (P := P)) false
  obtain ⟨x, hx⟩ := h₀.nonempty
  obtain ⟨y, hy⟩ := h₁.nonempty
  have hother₀ : ((boundaryComplex 2 T.child.late).space \
      endCircle (A := CircleComplex) (f := P.lateParameter) false).Nonempty :=
    ⟨y, h₁bd hy, fun hy₀ => disjoint_left.mp hdis hy₀ hy⟩
  have hother₁ : ((boundaryComplex 2 T.child.late).space \
      endCircle (A := CircleComplex) (f := P.lateParameter) true).Nonempty :=
    ⟨x, h₀bd hx, fun hx₁ => disjoint_left.mp hdis hx hx₁⟩
  obtain ⟨c₀, _, _, he₀⟩ := SurfaceBoundaryCircleInjection.exists_distinct_boundary_components
    T.child.late T.child.late_manifold h₀ h₀bd hother₀
  obtain ⟨c₁, _, _, he₁⟩ := SurfaceBoundaryCircleInjection.exists_distinct_boundary_components
    T.child.late T.child.late_manifold h₁ h₁bd hother₁
  refine ⟨c₀, c₁, ?_, he₀, he₁⟩
  intro he
  have hx₁ : x ∈ endCircle (A := CircleComplex) (f := P.lateParameter) true := by
    apply he₁.subset
    rw [← he]
    exact he₀.symm.subset hx
  exact disjoint_left.mp hdis hx hx₁

theorem late_boundary_not_preconnected (T : Node P) :
    ¬ IsPreconnected (boundaryComplex 2 T.child.late).space := by
  intro h
  letI : PreconnectedSpace (boundaryComplex 2 T.child.late).space :=
    Subtype.preconnectedSpace h
  obtain ⟨c₀, c₁, hc, _, _⟩ := T.late_two_boundary_components
  exact hc (Subsingleton.elim c₀ c₁)

end Node

/-- The annular part of a macro step yields a successor to which
the different-boundary-component arc step applies immediately. -/
theorem exists_actual_successor_with_two_boundary_components
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    (h0b : Disjoint S.trace0.space (boundaryComplex 2 D.early).space)
    (h1b : Disjoint S.trace1.space (boundaryComplex 2 D.late).space)
    (hbd : IsPreconnected (boundaryComplex 2 D.late).space)
    (hdet : ∀ z : WalledAnnularCutTopology.Circle, Function.Injective (FundamentalGroup.map
      (ActualAnnulusDetectorTransfer.originalLateMap C hf) z))
    {z : WalledAnnularCutTopology.Circle} (q : Path z z)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map
      ((ContinuousMap.inclusion h1).comp
        (ActualAnnulusHomologyTransfer.originalLateTraceMap C hf S)).continuous) ≠ 0) :
    ∃ T : WalledSurfaceCobordism.Data,
      ¬ IsPreconnected (boundaryComplex 2 T.late).space ∧
      T.lateEuler = D.lateEuler ∧ (T.HasMarkedProduct → D.HasMarkedProduct) := by
  obtain ⟨T⟩ := exists_actual_node hf P h0 h1 h0b h1b hbd hdet q hq
  exact ⟨T.child, T.late_boundary_not_preconnected, T.late_euler, T.reglue⟩

end RauzyN4.WalledAnnularCut
