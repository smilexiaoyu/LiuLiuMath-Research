import RauzyN4.CommonPointClassificationData

/-! Complete semantic classifications on the explicitly declared recursion-
closed catalogue. A two-point contact is not collapsed into a singleton;
remaining pair contacts are not asserted to be disks. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Classification
open Data FiniteData
set_option maxHeartbeats 4000000

theorem original_catalogue_types (s : StateId) :
    contact s=∅ ∨ (∃ x : R4,contact s={x}) ∨
    (∃ x y : R4,x ≠ y ∧ contact s={x,y}) ∨
    Nonempty (Set.Icc (0:ℝ) 1 ≃ₜ contact s) ∨ s ∈ pairIds := by
  rcases catalogue_partition s with h|h|⟨i,hi⟩|h|h
  · exact Or.inl (contact_empty_of_rank s h)
  · exact Or.inr (Or.inl ⟨contactPoint s,contact_singleton h⟩)
  · subst s
    exact Or.inr (Or.inr (Or.inl ⟨doublePointA,doublePointB,doublePoints_ne,contact_double i⟩))
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    subst s
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ArcGeometry.originalArcHomeomorph i⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Every catalogue state with at least three original placements is now
classified, not only the periodic witnesses selected to certify nonemptiness. -/
theorem original_higher_contact_types (s : StateId) (hs : 3 ≤ (config s).length) :
    contact s=∅ ∨ (∃ x : R4,contact s={x}) ∨
    (∃ x y : R4,x ≠ y ∧ contact s={x,y}) ∨
    Nonempty (Set.Icc (0:ℝ) 1 ≃ₜ contact s) := by
  rcases original_catalogue_types s with h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · have hp := pair_length s h
    omega

attribute [local instance] Classical.propDecidable

theorem actual_live_catalogue_count :
    (Finset.univ.filter (fun s : StateId => (contact s).Nonempty)).card=433 := by
  classical
  simp_rw [original_common_point_nonempty_iff]
  exact catalogue_live_count

/-- These are actual original-set counterexamples to the clique shortcut. -/
theorem reject_pairwise_shortcut : ∃ L : Family,
    (∀ p ∈ L,∀ q ∈ L,(realize [p,q]).Nonempty) ∧ realize L=∅ :=
  ⟨config (rejectedId 0),eight_actual_pairwise_counterexamples 0⟩

end RauzyN4.Coloured.Common.Classification
