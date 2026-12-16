import RauzyN4.OriginalCofaceProperTypeTable

/-! Proper exact-hit strata at EVERY original integer scale. An infinite
proper joint always has an exact-hit witness; a point joint does so exactly
when no excluded original cell contains that point. No stage sampling occurs. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata
open Faces
set_option autoImplicit false
set_option maxHeartbeats 20000000

theorem same_shift_card {A B : Cells} {b : Z4}
    (h : sameCells A (shiftCells b B)) : A.toFinset.card = B.toFinset.card := by
  change A.toFinset = (shiftCells b B).toFinset at h
  rw [h]
  have he : (shiftCells b B).toFinset = B.toFinset.image (fun c => (c.1,b+c.2)) := by
    ext c
    simp only [shiftCells,List.mem_toFinset,List.mem_map,Finset.mem_image]
  rw [he]
  apply Finset.card_image_of_injective
  rintro ⟨a,u⟩ ⟨c,v⟩ hac
  change (a,b+u) = (c,b+v) at hac
  have h := Prod.mk.inj hac
  exact Prod.ext h.1 (add_left_cancel h.2)

theorem all_scale_three_distinct_finite (r : Fin 12) (n : ℕ) (A : Cells)
    (hsub : ∀ c ∈ A, c ∈ level r n) (hcard : 3 ≤ A.toFinset.card) :
    (joint A).Finite := by
  by_cases hp : (joint A).Nonempty
  · have hn : A ≠ [] := by intro he; simp [he] at hcard
    obtain ⟨i,b,he⟩ := all_level_cofaces r n A hn hsub hp
    have hi : 3 ≤ (Table.row i).members.toFinset.card := by rwa [same_shift_card he] at hcard
    rw [row_joint_singleton A ⟨i,Table.row i,rfl⟩ b he (table_three_members_singleton i hi)]
    exact finite_singleton _
  · rw [Set.not_nonempty_iff_eq_empty.mp hp]
    exact finite_empty

theorem all_scale_proper_joint_point_or_infinite (r : Fin 12) (n : ℕ) (A : Cells)
    (hsub : ∀ c ∈ A, c ∈ level r n) (hcard : 2 ≤ A.toFinset.card)
    (hp : (joint A).Nonempty) :
    (∃ p : R4, joint A = {p}) ∨ (joint A).Infinite := by
  have hn : A ≠ [] := by intro he; simp [he] at hcard
  obtain ⟨i,b,he⟩ := all_level_cofaces r n A hn hsub hp
  have hi : 2 ≤ (Table.row i).members.toFinset.card := by rwa [same_shift_card he] at hcard
  rcases table_proper_point_or_arc i hi with hs | ⟨a,ha⟩
  · exact Or.inl ⟨_,row_joint_singleton A ⟨i,Table.row i,rfl⟩ b he hs⟩
  · exact Or.inr (row_joint_infinite A ⟨i,Table.row i,rfl⟩ b he a ha)

theorem all_scale_infinite_proper_exact (r : Fin 12) (n : ℕ) (A : Cells)
    (hsub : ∀ c ∈ A, c ∈ level r n) (hcard : 2 ≤ A.toFinset.card)
    (hA : (joint A).Infinite) : (exactStratum (level r n) A).Nonempty := by
  apply exactStratum_nonempty_of_infinite (level r n) A hA
  intro c hc hca
  apply all_scale_three_distinct_finite r n (c :: A)
  · intro d hd
    rcases List.mem_cons.mp hd with hdc | hd
    · exact hdc ▸ hc
    · exact hsub d hd
  · have hcm : c ∉ A.toFinset := by simpa only [List.mem_toFinset] using hca
    simpa only [List.toFinset_cons,Finset.card_insert_of_notMem hcm] using Nat.add_le_add_right hcard 1

/-- Full-tail all-scale rule: arc-like proper joints are genuine strata;
point joints must be maximal. Positivity alone is not enough. -/
theorem all_scale_proper_exact_criterion (r : Fin 12) (n : ℕ) (A : Cells)
    (hsub : ∀ c ∈ A, c ∈ level r n) (hcard : 2 ≤ A.toFinset.card) :
    (exactStratum (level r n) A).Nonempty ↔
      (joint A).Infinite ∨ ((joint A).Nonempty ∧
        ∀ c ∈ level r n, c ∉ A → joint (c :: A) = ∅) := by
  constructor
  · intro hex
    have hp := hex.mono (exactStratum_subset_joint (level r n) A)
    rcases all_scale_proper_joint_point_or_infinite r n A hsub hcard hp with ⟨p,hp⟩ | hinf
    · right
      refine ⟨hex.mono (exactStratum_subset_joint _ _),?_⟩
      intro c hc hca
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hpos
      have hzero := exactStratum_empty_of_singleton_extension (level r n) A p hp c hc hca hpos
      rw [hzero] at hex
      exact Set.not_nonempty_empty hex
    · exact Or.inl hinf
  · rintro (hinf | ⟨hp,hmax⟩)
    · exact all_scale_infinite_proper_exact r n A hsub hcard hinf
    · exact exactStratum_nonempty_of_no_extension _ _ hp hmax

end RauzyN4.Coloured.Common.Cofaces.ExactStrata
