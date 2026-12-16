import Mathlib.Topology.MetricSpace.Thickening

/-!
Candidate, awaiting native Lean and recursive foundation checks.

Saturate an open set V by adjoining each member of a pairwise disjoint
open family which meets V.  A single pass is already idempotent.  Every
work domain is then either wholly included or wholly disjoint, so later
operations supported in that family cannot create a new partial contact.

The metric cost is paid once: if every work domain has pairwise distances
less than delta, the entire saturation lies in the delta-thickening of V.
The family may be arbitrary; finiteness is not needed for this lemma.
No disk, replacement, sphere or ambient homeomorphism is supplied here.
-/

noncomputable section
open Set Metric Topology

namespace RauzyN4.BingDisjointOpenDomainSaturation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

/-- Actual one-pass saturation by pairwise disjoint open domains is open,
idempotent and monotone, and costs only one prescribed metric buffer.
The exact output set is part of the conclusion. -/
theorem exists_open_idempotent_saturation_of_disjoint_small_family
    {X ι : Type*} [PseudoMetricSpace X]
    (W : ι → Set X) (hWopen : ∀ i, IsOpen (W i))
    (hWdisjoint : Pairwise fun i j => Disjoint (W i) (W j))
    {V : Set X} (hV : IsOpen V)
    {delta : ℝ} (hdelta : 0 < delta)
    (hWsmall : ∀ i, ∀ x ∈ W i, ∀ y ∈ W i, dist x y < delta) :
    ∃ A : Set X,
      A = (V ∪ ⋃ (i : ι) (_hi : (W i ∩ V).Nonempty), W i) ∧
      IsOpen A ∧ V ⊆ A ∧
      (∀ i, W i ⊆ A ∨ Disjoint (W i) A) ∧
      (∀ i, (W i ∩ A).Nonempty ↔ (W i ∩ V).Nonempty) ∧
      (A ∪ ⋃ (i : ι) (_hi : (W i ∩ A).Nonempty), W i) = A ∧
      (∀ U : Set X, V ⊆ U →
        A ⊆ (U ∪ ⋃ (i : ι) (_hi : (W i ∩ U).Nonempty), W i)) ∧
      A ⊆ thickening delta V := by
  classical
  let saturate : Set X → Set X := fun S =>
    S ∪ ⋃ (i : ι) (_hi : (W i ∩ S).Nonempty), W i
  have hmem (S : Set X) (x : X) :
      x ∈ saturate S ↔ x ∈ S ∨ ∃ i, (W i ∩ S).Nonempty ∧ x ∈ W i := by
    simp only [saturate, mem_union, mem_iUnion, exists_prop]
  have hsub (S : Set X) : S ⊆ saturate S := by
    intro x hx
    exact (hmem S x).mpr (Or.inl hx)
  have hopen (S : Set X) (hS : IsOpen S) : IsOpen (saturate S) := by
    exact hS.union (isOpen_iUnion fun i => isOpen_iUnion fun _hi => hWopen i)
  have hselected (i : ι) :
      (W i ∩ saturate V).Nonempty ↔ (W i ∩ V).Nonempty := by
    constructor
    · rintro ⟨x, hxW, hxA⟩
      rcases (hmem V x).mp hxA with hxV | ⟨j, hjV, hxj⟩
      · exact ⟨x, hxW, hxV⟩
      · by_cases hij : i = j
        · subst j
          exact hjV
        · exact False.elim (Set.disjoint_left.mp (hWdisjoint hij) hxW hxj)
    · rintro ⟨x, hxW, hxV⟩
      exact ⟨x, hxW, hsub V hxV⟩
  have hwhole (i : ι) : W i ⊆ saturate V ∨ Disjoint (W i) (saturate V) := by
    by_cases hi : (W i ∩ V).Nonempty
    · left
      intro x hx
      exact (hmem V x).mpr (Or.inr ⟨i, hi, hx⟩)
    · right
      apply Set.disjoint_left.mpr
      intro x hxW hxA
      exact hi ((hselected i).mp ⟨x, hxW, hxA⟩)
  have hidem : saturate (saturate V) = saturate V := by
    apply Subset.antisymm
    · intro x hx
      rcases (hmem (saturate V) x).mp hx with hxA | ⟨i, hiA, hxi⟩
      · exact hxA
      · exact (hmem V x).mpr (Or.inr ⟨i, (hselected i).mp hiA, hxi⟩)
    · exact hsub (saturate V)
  have hmono (U : Set X) (hVU : V ⊆ U) : saturate V ⊆ saturate U := by
    intro x hx
    rcases (hmem V x).mp hx with hxV | ⟨i, hiV, hxi⟩
    · exact (hmem U x).mpr (Or.inl (hVU hxV))
    · obtain ⟨y, hyW, hyV⟩ := hiV
      exact (hmem U x).mpr (Or.inr ⟨i, ⟨y, hyW, hVU hyV⟩, hxi⟩)
  have hmetric : saturate V ⊆ thickening delta V := by
    intro x hx
    rcases (hmem V x).mp hx with hxV | ⟨i, hiV, hxi⟩
    · exact mem_thickening_iff.mpr ⟨x, hxV, by simpa only [dist_self] using hdelta⟩
    · obtain ⟨y, hyW, hyV⟩ := hiV
      exact mem_thickening_iff.mpr ⟨y, hyV, hWsmall i x hxi y hyW⟩
  exact ⟨saturate V, rfl, hopen V hV, hsub V, hwhole, hselected,
    hidem, hmono, hmetric⟩

end RauzyN4.BingDisjointOpenDomainSaturation
