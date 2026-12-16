import RauzyN4.RootNonseparation

/-! Every subset of a complete original root has connected complement;
for every closed subset, the complement is path connected. This is a genuine
original-set consequence, not an ANR or local-simple-connectedness claim. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

def planeRoot (r : Fin 12) : Set stablePlane := Subtype.val ⁻¹' rootContact r

theorem planeRoot_eq (r : Fin 12) : planeRoot r=planeTranslate 0 ∩ planeTranslate (rootAt r) := by
  ext x
  change ((x:R4) ∈ originalTile ∧ (x:R4) ∈ translatedTile (rootAt r)) ↔
    ((x:R4) ∈ translatedTile 0 ∧ (x:R4) ∈ translatedTile (rootAt r))
  rw [translatedTile_zero]

theorem planeRoot_interior_empty (r : Fin 12) : interior (planeRoot r)=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [planeRoot_eq] at hx
  have hi : x ∈ interior (planeTranslate 0) := interior_mono inter_subset_left hx
  have hr : x ∈ planeTranslate (rootAt r) := (interior_subset hx).2
  exact Set.disjoint_left.mp (original_translates_avoid_interior (rootAt_a3 r)
    (by decide : IsA3 0) (rootAt_ne_zero r)) hr hi

theorem rootFree_dense (r : Fin 12) : Dense (rootFree r) := by
  rw [rootFree_eq_complement]
  exact interior_eq_empty_iff_dense_compl.mp (planeRoot_interior_empty r)

/-- This quantifies over ALL subsets, not just finite complexes or unions of
coded pieces. It uses only density of the connected full-root complement. -/
theorem original_roots_hereditarily_nonseparating (r : Fin 12) (C : Set stablePlane)
    (hC : C ⊆ planeRoot r) : IsConnected Cᶜ := by
  have hsub : rootFree r ⊆ Cᶜ := by
    intro x hx hc
    rw [rootFree_eq_complement] at hx
    exact hx (hC hc)
  apply (rootFree_isPathConnected r).isConnected.subset_closure hsub
  rw [(rootFree_dense r).closure_eq]
  exact subset_univ _

/-- Closed-subset complements admit actual paths in the original stable
plane. Global hereditary nonseparation is stronger than the one-root test,
but does not imply the missing local complement/ANR hypotheses by itself. -/
theorem original_roots_closed_subsets_pathConnected (r : Fin 12) (C : Set stablePlane)
    (hclosed : IsClosed C) (hC : C ⊆ planeRoot r) : IsPathConnected Cᶜ := by
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  have h0 : planeZero ∈ rootFree r := by
    simpa only [planeLatticePoint_zero] using latticePoint_in_rootFree r (by decide : IsA3 0)
  have hsub : rootFree r ⊆ Cᶜ := by
    intro x hx hc
    rw [rootFree_eq_complement] at hx
    exact hx (hC hc)
  refine ⟨planeZero,hsub h0,?_⟩
  intro x hx
  exact (join_from_closure_in_open hclosed.isOpen_compl (rootFree_isPathConnected r) hsub
    ((rootFree_dense r) x) hx h0).symm

end RauzyN4
