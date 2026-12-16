import RauzyN4.R148ActualSphereSides
import RauzyN4.RootComplementTopology

/-! The written proper-subset nonseparation step.  The two genuine global
domains must be preconnected; local M0 is not substituted for this input. -/
noncomputable section
open Set Topology TopologicalSpace
open DifferentialGeometry.Topology
namespace RauzyN4.R148ProperCompactComplement
open R148ActualSphereCompactification R148ActualSphereSides
set_option autoImplicit false
set_option Elab.async false

/-- Two connected sets become connected through one point in both closures.
Any intermediate set containing this union is connected if the union is dense. -/
theorem preconnected_of_dense_sides_and_bridge
    {X : Type} [TopologicalSpace X] (I O W : Set X)
    (hI : IsPreconnected I) (hO : IsPreconnected O)
    (hIW : I ⊆ W) (hOW : O ⊆ W) (hdense : closure (I ∪ O) = univ)
    (p : X) (hpW : p ∈ W) (hpI : p ∈ closure I) (hpO : p ∈ closure O) :
    IsPreconnected W := by
  have hIp : IsPreconnected (insert p I) :=
    hI.subset_closure (subset_insert _ _) (insert_subset hpI subset_closure)
  have hOp : IsPreconnected (insert p O) :=
    hO.subset_closure (subset_insert _ _) (insert_subset hpO subset_closure)
  have hU := hIp.union p (mem_insert _ _) (mem_insert _ _) hOp
  apply hU.subset_closure (union_subset (insert_subset hpW hIW) (insert_subset hpW hOW))
  have hsub : I ∪ O ⊆ insert p I ∪ insert p O :=
    union_subset_union (subset_insert _ _) (subset_insert _ _)
  intro x _
  exact closure_mono hsub (hdense.symm ▸ mem_univ x)

theorem closure_inside : closure inside = sphereTile := by
  apply Subset.antisymm
  · apply sphereTile_isClosed.closure_subset_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, interior_subset hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    apply mem_closure_image planeToSphere.continuous.continuousAt
    rwa [original_regular_closed]

theorem boundary_subset_closure_inside : actualSphereBoundary ⊆ closure inside := by
  rw [closure_inside, actualSphereBoundary_eq_frontier]
  exact sphereTile_isClosed.frontier_subset

theorem boundary_subset_closure_outside : actualSphereBoundary ⊆ closure outside := by
  rw [actualSphereBoundary_eq_frontier, frontier_eq_closure_inter_closure]
  exact inter_subset_right

theorem sides_dense : closure (inside ∪ outside) = univ := by
  rw [closure_union, closure_inside]
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ sphereTile
  · exact Or.inl hx
  · exact Or.inr (subset_closure hx)

theorem inside_preconnected : IsPreconnected inside :=
  (original_interior_isPathConnected.image planeToSphere.continuous).isConnected.isPreconnected

/-- This actual complement theorem retains exactly the missing global
outside connectedness input.  Properness supplies an actual bridge point. -/
theorem proper_boundary_complement_preconnected
    (houtside : IsPreconnected outside) (K : Set SphereThree)
    (hK : K ⊆ actualSphereBoundary) (hproper : K ≠ actualSphereBoundary) :
    IsPreconnected Kᶜ := by
  have hex : ∃ p, p ∈ actualSphereBoundary ∧ p ∉ K := by
    by_contra h
    apply hproper
    apply Subset.antisymm hK
    intro p hp
    by_contra hpK
    exact h ⟨p, hp, hpK⟩
  obtain ⟨p, hp, hpK⟩ := hex
  have hcomp : omega ⊆ Kᶜ := compl_subset_compl.mpr hK
  have hI : inside ⊆ Kᶜ := by
    rw [omega_eq_inside_union_outside] at hcomp
    exact subset_union_left.trans hcomp
  have hO : outside ⊆ Kᶜ := by
    rw [omega_eq_inside_union_outside] at hcomp
    exact subset_union_right.trans hcomp
  exact preconnected_of_dense_sides_and_bridge inside outside Kᶜ inside_preconnected houtside
    hI hO sides_dense p hpK (boundary_subset_closure_inside hp) (boundary_subset_closure_outside hp)

end RauzyN4.R148ProperCompactComplement
