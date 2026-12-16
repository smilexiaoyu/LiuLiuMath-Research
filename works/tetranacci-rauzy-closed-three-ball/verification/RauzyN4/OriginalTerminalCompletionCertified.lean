import RauzyN4.WalledArcDiskProducer
import RauzyN4.WalledDiskCut
import RauzyN4.WalledHierarchyInduction
import RauzyN4.OriginalSlabWalledCoordinates

/-!
The actual proper-arc producer closes the finite walled hierarchy.
The final declaration has the expanded original TerminalCompletion
type, so it does not take the goal constant, a hierarchy oracle, a
marked disk, or a positive-genus completion premise as an input.
This source is a candidate until the fixed native kernel and the
independent dependency/axiom/fresh-replay gates have all succeeded.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalTerminalCompletionCertified

open SphericalCoreDomains FiniteCapDecomposition R148ActualSphereCompactification

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem actual_arc_steps : WalledHierarchyInduction.ActualArcSteps := by
  intro D hbd
  obtain ⟨C⟩ := WalledProperArcChoice.exists_actual_choice D hbd
  obtain ⟨Q⟩ := WalledArcDiskProducer.exists_actual_disk D C.boundaryArc
  exact WalledDiskCut.exists_actual_successor_of_choice D C Q

theorem actual_marked_hierarchy :
    ∀ D : WalledSurfaceCobordism.Data, D.HasMarkedProduct :=
  WalledHierarchyInduction.markedProduct_of_actual_arc_steps actual_arc_steps

theorem original_terminal_completion :
    ∀ O : Set SphereThree, ControlledDomain O → Oᶜ.Nonempty →
      ChartwiseSphereFilling O → CompletionBoundaryCharts.HasBoundaryCompletion ↥O :=
  OriginalSlabWalledCoordinates.terminalCompletion_of_walled_hierarchy actual_marked_hierarchy

end RauzyN4.OriginalTerminalCompletionCertified
