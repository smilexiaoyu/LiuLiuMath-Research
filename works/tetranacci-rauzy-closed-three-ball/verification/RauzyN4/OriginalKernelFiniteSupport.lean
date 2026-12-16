import RauzyN4.FrozenOriginalKernelCoverageGoal

/-! Finite ordinary support extracted from actual subgroup-closure witnesses.
The finite support depends on the supplied finite set; no uniform finite
generation assertion is made about an infinite generated subgroup.
-/

noncomputable section
open Set Classical

namespace RauzyN4.OriginalKernelFiniteSupport

set_option autoImplicit false
set_option Elab.async false

variable {G : Type} [Group G]

theorem finite_support_of_mem_closure (X : Set G) {g : G}
    (hg : g ∈ Subgroup.closure X) :
    ∃ T : Finset G, (↑T : Set G) ⊆ X ∧ g ∈ Subgroup.closure (↑T : Set G) := by
  classical
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    refine ⟨{g}, ?_, Subgroup.subset_closure (by simp)⟩
    intro x hx
    have hxg : x = g := by simpa using hx
    exact hxg.symm ▸ hg
  | one =>
    exact ⟨∅, by simp, (Subgroup.closure (↑(∅ : Finset G) : Set G)).one_mem⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨S, hS, hxS⟩ := ihx
    obtain ⟨T, hT, hyT⟩ := ihy
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hS hz
      · exact hT hz
    · exact (Subgroup.closure (↑(S ∪ T) : Set G)).mul_mem
        (Subgroup.closure_mono (fun _ hz => Finset.mem_union.mpr (Or.inl hz)) hxS)
        (Subgroup.closure_mono (fun _ hz => Finset.mem_union.mpr (Or.inr hz)) hyT)
  | inv x hx ih =>
    obtain ⟨S, hS, hxS⟩ := ih
    exact ⟨S, hS, (Subgroup.closure (↑S : Set G)).inv_mem hxS⟩

theorem finite_support_of_finite_subset (X : Set G) (S : Finset G)
    (hS : ∀ g ∈ S, g ∈ Subgroup.closure X) :
    ∃ T : Finset G, (↑T : Set G) ⊆ X ∧
      ∀ g ∈ S, g ∈ Subgroup.closure (↑T : Set G) := by
  classical
  revert hS
  induction S using Finset.induction_on with
  | empty =>
    intro hS
    exact ⟨∅, by simp, by simp⟩
  | @insert a S ha ih =>
    intro hS
    obtain ⟨T, hTX, hST⟩ := ih (fun g hg => hS g (Finset.mem_insert_of_mem hg))
    obtain ⟨R, hRX, haR⟩ :=
      finite_support_of_mem_closure X (hS a (Finset.mem_insert_self a S))
    refine ⟨R ∪ T, ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_union.mp hg with hg | hg
      · exact hRX hg
      · exact hTX hg
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Subgroup.closure_mono
          (fun _ hz => Finset.mem_union.mpr (Or.inl hz)) haR
      · exact Subgroup.closure_mono
          (fun _ hz => Finset.mem_union.mpr (Or.inr hz)) (hST g hg)

end RauzyN4.OriginalKernelFiniteSupport
