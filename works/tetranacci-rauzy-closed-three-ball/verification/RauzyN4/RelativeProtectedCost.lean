import RauzyN4.RelativeInnerPresentation

/-! Remove the protected boundary's unchanged complexity from both sides
of the actual compression budget. This counts only the available unprotected
boundary complexity; it is not a genus-stabilization assertion. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeProtectedCost
open MixedCoreGoal RelativeInnerCoreGoal ActualBoundaryComplexity RelativeInnerPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U:Set E}

theorem protected_cost_split (S:Set E)(C:MultiCoreIn U)(hS:Protected S C) :
    ∃v:ℕ,cost C=v+pieceCost S := by
  obtain ⟨j,hj,_⟩:=hS
  letI:Finite (boundaryComplex 3 C.complex).faces:=(boundaryComplex_faces_finite 3 C.complex).to_subtype
  refine ⟨otherComponentComplexity (boundaryComplex 3 C.complex) j,?_⟩
  change ActualBoundaryComplexityGoal.componentComplexity (boundaryComplex 3 C.complex)=_
  rw [componentComplexity_split_selected,hj]

theorem relative_steps_budget (S:Set E)(C T:MultiCoreIn U)(hC:Protected S C)(hT:Protected S T)
    (n:ℕ)(hn:n+cost T≤cost C) :
    n+(cost T-pieceCost S)≤cost C-pieceCost S := by
  obtain ⟨a,ha⟩:=protected_cost_split S C hC
  obtain ⟨b,hb⟩:=protected_cost_split S T hT
  omega

theorem relative_loops_budget (S:Set E)(C:MultiCoreIn U)(hS:Protected S C)
    (x:C.carrier)(d:Result S C x) :
    d.loops.length+(cost d.terminal-pieceCost S)≤cost C-pieceCost S :=
  relative_steps_budget S C d.terminal hS d.root_protected _ (total_loop_cost S C x d)

end RauzyN4.RelativeProtectedCost
