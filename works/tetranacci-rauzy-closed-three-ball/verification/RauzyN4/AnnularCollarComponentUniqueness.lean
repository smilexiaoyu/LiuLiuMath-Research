import RauzyN4.AnnularCollaredClosedCover

/-! Orienting a two-component collar cannot exchange its two actual
components: the whole range and the zero section are fixed.  This records
component equality using actual connectivity and disjoint open components. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology

namespace RauzyN4.AnnularCollaredClosedCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [PathConnectedSpace A] {e : Bool × A → X}
  (c d : ThreeManifold.TwoSidedCollar e)

private theorem component_subset_of_same_range (hdc : d.range = c.range) (i : Bool) :
    component d i ⊆ component c i := by
  have hpc : IsPreconnected (component d i) :=
    isPreconnected_range (continuous_componentMap d i)
  have hsub : component d i ⊆ component c false ∪ component c true :=
    (component_subset_range d i).trans
      (hdc.subset.trans (components_union c).symm.subset)
  have hsplit := IsPreconnected.subset_or_subset
    (isOpen_component c false) (isOpen_component c true)
    (components_disjoint c) hsub hpc
  let a0 : A := Classical.arbitrary A
  have hzeroD : e (i, a0) ∈ component d i := ⟨(a0, 0), d.zero_eq (i, a0)⟩
  have hzeroC : e (i, a0) ∈ component c i := ⟨(a0, 0), c.zero_eq (i, a0)⟩
  cases i with
  | false =>
      rcases hsplit with h | h
      · exact h
      · exact False.elim (Set.disjoint_left.mp (components_disjoint c) hzeroC (h hzeroD))
  | true =>
      rcases hsplit with h | h
      · exact False.elim (Set.disjoint_left.mp (components_disjoint c) (h hzeroD) hzeroC)
      · exact h

theorem component_eq_of_same_range (hdc : d.range = c.range) (i : Bool) :
    component d i = component c i :=
  Subset.antisymm (component_subset_of_same_range c d hdc i)
    (component_subset_of_same_range d c hdc.symm i)

end RauzyN4.AnnularCollaredClosedCover
