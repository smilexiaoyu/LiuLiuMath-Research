import RauzyN4.R148ProperCompactComplement
import DifferentialGeometry.Topology.SphereSeparation.ComponentCount
import DifferentialGeometry.Topology.SphereSeparation.ReducedH0

/-! The actual exterior component is recovered from the actual integer reduced H₀.

The only global input here is an integer reduced-singular-H₀ isomorphism for the
literal open complement `omega`.  The proof keeps the literal side decomposition
from `R148ActualSphereSides`: it does not identify the boundary with a sphere and
it does not replace global connectedness by a local M0 or portal graph.
-/

noncomputable section
open CategoryTheory Set Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.SphereSeparation

namespace RauzyN4.R148ActualExteriorConnected

open R148ActualSphereCompactification R148ActualSphereSides
open R148ProperCompactComplement

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem outside_isConnected_of_omega_reducedSingularH0_iso_int
    (hH0 : Nonempty
      (reducedSingularH0 (TopCat.of (omega : Set SphereThree)) ≅
        ModuleCat.of ℤ ℤ)) :
    IsConnected outside := by
  letI : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  letI : Nonempty (omega : Set SphereThree) := by
    refine ⟨⟨infinity, ?_⟩⟩
    rw [omega_eq_inside_union_outside]
    exact Or.inr infinity_mem_outside
  letI : LocallyPathConnectedSpace (omega : Set SphereThree) :=
    omega_isOpen.locallyPathConnectedSpace
  have hcount :
      Nonempty (ConnectedComponents (omega : Set SphereThree) ≃ Fin 2) :=
    connectedComponents_equiv_fin_two_of_reducedSingularH0_iso_int
      (TopCat.of (omega : Set SphereThree)) hH0
  have hopen : IsOpen (actualSphereBoundaryᶜ : Set SphereThree) := by
    simpa only [omega] using omega_isOpen
  have hcount' :
      Nonempty (ConnectedComponents (actualSphereBoundaryᶜ : Set SphereThree) ≃ Fin 2) := by
    exact hcount
  let p : ComplementPair actualSphereBoundary :=
    complementPairOfComponentCount (S := actualSphereBoundary) hopen hcount'
  have hinside_compl : inside ⊆ actualSphereBoundaryᶜ := by
    change inside ⊆ omega
    rw [omega_eq_inside_union_outside]
    exact subset_union_left
  have houtside_compl : outside ⊆ actualSphereBoundaryᶜ := by
    change outside ⊆ omega
    rw [omega_eq_inside_union_outside]
    exact subset_union_right
  have hinside_nonempty : inside.Nonempty := by
    obtain ⟨x, hx, _⟩ := original_interior_isPathConnected
    exact ⟨planeToSphere x, ⟨x, hx, rfl⟩⟩
  have hfrom_pair :
      ∀ (q : ComplementPair actualSphereBoundary), inside ⊆ q.left →
        IsConnected outside := by
    intro q hinside_left
    have hleft_compl : q.left ⊆ inside ∪ outside := by
      rw [← omega_eq_inside_union_outside]
      exact q.left_subset_compl
    have hleft_side : q.left ⊆ inside ∨ q.left ⊆ outside :=
      q.isConnected_left.isPreconnected.subset_or_subset
        inside_isOpen outside_isOpen inside_disjoint_outside hleft_compl
    have hleft_inside : q.left ⊆ inside := by
      rcases hleft_side with h | h
      · exact h
      · obtain ⟨x, hx⟩ := hinside_nonempty
        exact (Set.disjoint_left.mp inside_disjoint_outside hx
          (h (hinside_left hx))).elim
    have houtside_eq : outside = q.right := by
      apply Subset.antisymm
      · intro x hx
        have hxcomp : x ∈ actualSphereBoundaryᶜ := houtside_compl hx
        rw [← q.union_eq_compl] at hxcomp
        rcases hxcomp with hxleft | hxright
        · exact (Set.disjoint_left.mp inside_disjoint_outside
            (hleft_inside hxleft) hx).elim
        · exact hxright
      · intro x hx
        have hxcomp : x ∈ actualSphereBoundaryᶜ := q.right_subset_compl hx
        change x ∈ omega at hxcomp
        rw [omega_eq_inside_union_outside] at hxcomp
        rcases hxcomp with hxinside | hxoutside
        · exact (Set.disjoint_left.mp q.disjoint (hinside_left hxinside) hx).elim
        · exact hxoutside
    rw [houtside_eq]
    exact q.isConnected_right
  have hinside_side : inside ⊆ p.left ∨ inside ⊆ p.right :=
    p.subset_left_or_subset_right inside_preconnected hinside_compl
  rcases hinside_side with hleft | hright
  · exact hfrom_pair p hleft
  · apply hfrom_pair p.swap
    exact hright

theorem outside_isPreconnected_of_omega_reducedSingularH0_iso_int
    (hH0 : Nonempty
      (reducedSingularH0 (TopCat.of (omega : Set SphereThree)) ≅
        ModuleCat.of ℤ ℤ)) :
    IsPreconnected outside :=
  (outside_isConnected_of_omega_reducedSingularH0_iso_int hH0).isPreconnected

theorem outside_isPathConnected_of_omega_reducedSingularH0_iso_int
    (hH0 : Nonempty
      (reducedSingularH0 (TopCat.of (omega : Set SphereThree)) ≅
        ModuleCat.of ℤ ℤ)) :
    IsPathConnected outside := by
  letI : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  exact outside_isOpen.isConnected_iff_isPathConnected.mp
    (outside_isConnected_of_omega_reducedSingularH0_iso_int hH0)

theorem outside_pathConnectedSpace_of_omega_reducedSingularH0_iso_int
    (hH0 : Nonempty
      (reducedSingularH0 (TopCat.of (omega : Set SphereThree)) ≅
        ModuleCat.of ℤ ℤ)) :
    PathConnectedSpace (outside : Set SphereThree) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (outside_isPathConnected_of_omega_reducedSingularH0_iso_int hH0)

end RauzyN4.R148ActualExteriorConnected
