import RauzyN4.FiniteKernelCommutatorGoal

/-! Finite commutator witnesses produced inside the original local kernel.

The proof uses the already established perfection of the literal κ only
after extracting finite support from ordinary subgroup-closure induction.
Each finite source subgroup can be enlarged so that its inclusion becomes
zero after abelianization.  The enlarged subgroup is NOT asserted perfect.
-/

noncomputable section
open Set Topology Classical

namespace RauzyN4.OriginalKernelCommutatorSupport
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open FiniteKernelCommutatorGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

section FiniteSupport
variable {G : Type*} [Group G]

theorem closure_finset_mono {S T : Finset G} (h : S ⊆ T) :
    Subgroup.closure (↑S : Set G) ≤ Subgroup.closure (↑T : Set G) :=
  Subgroup.closure_mono (fun _ hx => h hx)

/-- Membership in the commutator uses finitely many actual group elements.
The proof follows ordinary closure, so no ambient normal closure or
unrestricted conjugating elements are introduced. -/
theorem finite_support_of_mem_commutator {g : G} (hg : g ∈ commutator G) :
    ∃ T : Finset G, g ∈
      ⁅Subgroup.closure (↑T : Set G), Subgroup.closure (↑T : Set G)⁆ := by
  classical
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    refine ⟨{u, v}, Subgroup.commutator_mem_commutator ?_ ?_⟩
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  | one =>
    exact ⟨∅, Subgroup.one_mem _⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨S, hS⟩ := ihx
    obtain ⟨T, hT⟩ := ihy
    have hSU : Subgroup.closure (↑S : Set G) ≤
        Subgroup.closure (↑(S ∪ T) : Set G) :=
      closure_finset_mono Finset.subset_union_left
    have hTU : Subgroup.closure (↑T : Set G) ≤
        Subgroup.closure (↑(S ∪ T) : Set G) :=
      closure_finset_mono Finset.subset_union_right
    refine ⟨S ∪ T, ?_⟩
    exact Subgroup.mul_mem _
      (Subgroup.commutator_mono hSU hSU hS)
      (Subgroup.commutator_mono hTU hTU hT)
  | inv x hx ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨T, Subgroup.inv_mem _ hT⟩

/-- One finite support works simultaneously for every prescribed element,
and contains the prescribed set itself. -/
theorem finite_support_of_finite_commutator_set (S : Finset G)
    (hS : ∀ g ∈ S, g ∈ commutator G) :
    ∃ T : Finset G, S ⊆ T ∧
      Subgroup.closure (↑S : Set G) ≤
        ⁅Subgroup.closure (↑T : Set G), Subgroup.closure (↑T : Set G)⁆ := by
  classical
  revert hS
  induction S using Finset.induction_on with
  | empty =>
    intro hS
    refine ⟨∅, Finset.Subset.refl _, ?_⟩
    rw [Finset.coe_empty, Subgroup.closure_empty]
    exact bot_le
  | @insert g S hg ih =>
    intro hS
    obtain ⟨T, hST, hT⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    obtain ⟨V, hV⟩ := finite_support_of_mem_commutator (hS g (Finset.mem_insert_self _ _))
    let W : Finset G := insert g (T ∪ V)
    have hTW : T ⊆ W := by
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    have hVW : V ⊆ W := by
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    have hTle := closure_finset_mono hTW
    have hVle := closure_finset_mono hVW
    refine ⟨W, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact hTW (hST hx)
    · apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Subgroup.commutator_mono hVle hVle hV
      · exact Subgroup.commutator_mono hTle hTle
          (hT (Subgroup.subset_closure hx))

/-- Any subgroup covering the produced witnesses also contains the
prescribed source subgroup in its OWN commutator.  This is the interface
used by actual finite PL-source coverage. -/
theorem commutator_support_in_cover {S T : Finset G}
    (hST : Subgroup.closure (↑S : Set G) ≤
      (commutator (Subgroup.closure (↑T : Set G))).map
        (Subgroup.closure (↑T : Set G)).subtype)
    (J : Subgroup G) (hTJ : (↑T : Set G) ⊆ J) :
    Subgroup.closure (↑S : Set G) ≤ (commutator J).map J.subtype := by
  have hTle : Subgroup.closure (↑T : Set G) ≤ J :=
    (Subgroup.closure_le _).mpr hTJ
  rw [Subgroup.map_subtype_commutator] at hST ⊢
  exact hST.trans (Subgroup.commutator_mono hTle hTle)

/-- The literal inclusion of the smaller subgroup, followed by the
abelianization of the larger subgroup, is the trivial homomorphism. -/
theorem inclusion_abelianized_eq_one_of_le_commutator
    {P Q : Subgroup G} (hPQ : P ≤ Q)
    (hcomm : P ≤ (commutator Q).map Q.subtype) :
    (Abelianization.of (G := Q)).comp (Subgroup.inclusion hPQ) = 1 := by
  ext x
  change Abelianization.of (G := Q) (Subgroup.inclusion hPQ x) = 1
  have hm : Subgroup.inclusion hPQ x ∈ commutator Q := by
    obtain ⟨y, hy, hyx⟩ := hcomm x.property
    have heq : y = Subgroup.inclusion hPQ x := Subtype.ext hyx
    exact heq ▸ hy
  rw [← Abelianization.ker_of (G := Q)] at hm
  exact MonoidHom.mem_ker.mp hm

end FiniteSupport

/-- Produces the frozen finite-support target from the proved perfection
of the SAME original kernel.  No finite generation, perfect finite stage,
source-surjectivity or geometric detection premise is requested. -/
theorem original_finite_kernel_commutator_support : FrozenFiniteKernelCommutatorSupport := by
  intro inside O hO a S
  have hp := OriginalBoundaryLocalH1Certified.same_local_kernel_commutator_top inside O hO a
  obtain ⟨T, hST, hT⟩ := finite_support_of_finite_commutator_set S (by
    intro g hg
    rw [hp]
    trivial)
  refine ⟨T, hST, ?_⟩
  rwa [Subgroup.map_subtype_commutator]

theorem original_frozen_goal : FrozenFiniteKernelCommutatorSupport :=
  original_finite_kernel_commutator_support

/-- The witnesses are selected BEFORE the actual covering subgroup.  Thus
a later geometric producer may choose any finite family of actual sources
whose ordinary image contains those witnesses. -/
theorem original_finite_support_for_all_covers
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (a : ↥(openSide inside ∩ O)) (S : Finset (localKernel inside O a)) :
    ∃ T : Finset (localKernel inside O a), S ⊆ T ∧
      ∀ J : Subgroup (localKernel inside O a), (↑T : Set (localKernel inside O a)) ⊆ J →
        Subgroup.closure (↑S : Set (localKernel inside O a)) ≤
          (commutator J).map J.subtype := by
  obtain ⟨T, hST, hcomm⟩ := original_finite_kernel_commutator_support inside O hO a S
  exact ⟨T, hST, fun J hTJ => commutator_support_in_cover hcomm J hTJ⟩

/-- Every finite subgroup stage has a finite enlarged stage whose actual
inclusion is zero after abelianization.  This does not assert that either
stage is perfect or that one stage equals all of κ. -/
theorem original_finite_stage_abelianized_inclusion
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (a : ↥(openSide inside ∩ O)) (S : Finset (localKernel inside O a)) :
    ∃ T : Finset (localKernel inside O a), S ⊆ T ∧
      ∃ hST : Subgroup.closure (↑S : Set (localKernel inside O a)) ≤
          Subgroup.closure (↑T : Set (localKernel inside O a)),
        (Abelianization.of (G := Subgroup.closure (↑T : Set (localKernel inside O a)))).comp
          (Subgroup.inclusion hST) = 1 := by
  obtain ⟨T, hST, hcomm⟩ := original_finite_kernel_commutator_support inside O hO a S
  let hle := closure_finset_mono hST
  exact ⟨T, hST, hle, inclusion_abelianized_eq_one_of_le_commutator hle hcomm⟩

/-- A finitely generated image of an actual finite source can be refined
directly, without selecting a particular generating set in the caller. -/
theorem original_finitely_generated_subgroup_refinement
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (a : ↥(openSide inside ∩ O)) (P : Subgroup (localKernel inside O a)) (hP : P.FG) :
    ∃ Q : Subgroup (localKernel inside O a), Q.FG ∧
      ∃ hPQ : P ≤ Q,
        P ≤ (commutator Q).map Q.subtype ∧
        (Abelianization.of (G := Q)).comp (Subgroup.inclusion hPQ) = 1 := by
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨T, hST, hcomm⟩ := original_finite_kernel_commutator_support inside O hO a S
  let Q := Subgroup.closure (↑T : Set (localKernel inside O a))
  have hQ : Q.FG := ⟨T, rfl⟩
  have hle : Subgroup.closure (↑S : Set (localKernel inside O a)) ≤ Q :=
    closure_finset_mono hST
  exact ⟨Q, hQ, hle, hcomm, inclusion_abelianized_eq_one_of_le_commutator hle hcomm⟩

end RauzyN4.OriginalKernelCommutatorSupport
