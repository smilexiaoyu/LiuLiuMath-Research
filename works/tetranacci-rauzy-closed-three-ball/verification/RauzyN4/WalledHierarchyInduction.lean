import RauzyN4.WalledAnnularCutFactory

/-!
Termination of the actual walled hierarchy.  An annular cut preserves
Euler characteristic and creates two actual late boundary components;
the following proper-arc cut raises Euler characteristic by one.  The
natural measure is proved to decrease, including the initially closed
case, and products are reglued with their complete marked walls.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledHierarchyInduction

open WalledSurfaceCobordism

local instance : DecidableEq E3 := Classical.decEq _

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The output of an actual proper-arc cut.  This proposition is used
only as an explicit premise in the reduction below. -/
def ActualArcSteps : Prop :=
  ∀ D : WalledSurfaceCobordism.Data,
    ¬ IsPreconnected (boundaryComplex 2 D.late).space →
    ∃ T : WalledSurfaceCobordism.Data,
      (boundaryComplex 2 T.late).space.Nonempty ∧
      T.lateEuler = D.lateEuler + 1 ∧
      (T.HasMarkedProduct → D.HasMarkedProduct)

theorem actual_macro_step (arcSteps : ActualArcSteps)
    (D : WalledSurfaceCobordism.Data) (hnot : ¬ IsPLBall 2 D.late.space) :
    ∃ T : WalledSurfaceCobordism.Data,
      (boundaryComplex 2 T.late).space.Nonempty ∧
      T.lateEuler = D.lateEuler + 1 ∧
      (T.HasMarkedProduct → D.HasMarkedProduct) := by
  by_cases hbd : IsPreconnected (boundaryComplex 2 D.late).space
  · obtain ⟨S, hSbd, hSχ, hSD⟩ :=
      WalledAnnularCutFactory.exists_actual_successor D hbd hnot
    obtain ⟨T, hTbd, hTχ, hTS⟩ := arcSteps S hSbd
    exact ⟨T, hTbd, by rw [hTχ, hSχ], fun h => hSD (hTS h)⟩
  · exact arcSteps D hbd

/-- Strong induction uses only actual successors with a smaller
proved measure.  The terminal disk case and every annular step are
already constructed; this theorem isolates the remaining arc producer. -/
theorem markedProduct_of_actual_arc_steps (arcSteps : ActualArcSteps) :
    ∀ D : WalledSurfaceCobordism.Data, D.HasMarkedProduct := by
  have aux : ∀ n : ℕ, ∀ D : WalledSurfaceCobordism.Data,
      D.complexity = n → D.HasMarkedProduct := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro D hDn
        by_cases hdisk : IsPLBall 2 D.late.space
        · exact D.markedProduct_of_late_disk hdisk
        · obtain ⟨T, hTbd, hTχ, hTD⟩ := actual_macro_step arcSteps D hdisk
          have hlt : T.complexity < n := by
            rw [← hDn]
            exact D.complexity_lt_of_euler_step T hTbd hTχ
          exact hTD (ih T.complexity hlt T rfl)
  exact fun D => aux D.complexity D rfl

end RauzyN4.WalledHierarchyInduction
