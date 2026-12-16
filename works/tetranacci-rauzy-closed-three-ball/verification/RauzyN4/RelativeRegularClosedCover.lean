import Mathlib.Topology.Constructions

/-!
Relative closed-cover geometry for a compact core whose protected root is
interior relative to its ambient closed end.  The new boundary remains in the
ambient interior of the end.  All sets and inclusion maps are literal.
-/

open Set Topology

namespace RauzyN4.RelativeRegularClosedCover

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A regular closed set remains regular closed in any containing subspace. -/
theorem subtype_regularClosed {A U : Set X} (hAU : A ⊆ U)
    (hA : closure (interior A) = A) :
    closure (interior ((Subtype.val : U → X) ⁻¹' A)) =
      (Subtype.val : U → X) ⁻¹' A := by
  have hAc : IsClosed A := hA ▸ isClosed_closure
  have hPc : IsClosed ((Subtype.val : U → X) ⁻¹' A) :=
    hAc.preimage continuous_subtype_val
  refine hPc.closure_interior_subset.antisymm ?_
  intro x hx
  have himage : (Subtype.val : U → X) ''
      ((Subtype.val : U → X) ⁻¹' interior A) = interior A := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hAU (interior_subset hy)⟩, hy, rfl⟩
  have hxcl : x ∈ closure ((Subtype.val : U → X) ⁻¹' interior A) := by
    rw [closure_subtype, himage, hA]
    exact hx
  exact closure_mono
    (preimage_interior_subset_interior_preimage continuous_subtype_val) hxcl

/-- At a point in the ambient interior of the subspace, relative interior is
ambient interior.  This is the local open-embedding argument in set form. -/
theorem mem_interior_of_subtype_mem_interior {A U : Set X} (x : U)
    (hxU : (x : X) ∈ interior U)
    (hx : x ∈ interior ((Subtype.val : U → X) ⁻¹' A)) :
    (x : X) ∈ interior A := by
  obtain ⟨V, hV, hVP⟩ := IsInducing.subtypeVal.isOpen_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : U → X) ⁻¹' A)))
  have hxV : (x : X) ∈ V := by
    change x ∈ (Subtype.val : U → X) ⁻¹' V
    rwa [hVP]
  refine mem_interior.mpr ⟨V ∩ interior U, ?_, hV.inter isOpen_interior,
    ⟨hxV, hxU⟩⟩
  intro y hy
  have hy' : (⟨y, interior_subset hy.2⟩ : U) ∈
      (Subtype.val : U → X) ⁻¹' V := hy.1
  rw [hVP] at hy'
  have hyA : (⟨y, interior_subset hy.2⟩ : U) ∈
      (Subtype.val : U → X) ⁻¹' A := interior_subset hy'
  exact hyA

/-- Removing a protected root from an ambient boundary leaves exactly the
relative frontier in the closed end. -/
theorem subtype_frontier_eq {A U S B : Set X}
    (hA : IsClosed A) (hfront : frontier A = S ∪ B)
    (hS : (Subtype.val : U → X) ⁻¹' S ⊆
      interior ((Subtype.val : U → X) ⁻¹' A))
    (hB : B ⊆ interior U) :
    frontier ((Subtype.val : U → X) ⁻¹' A) =
      (Subtype.val : U → X) ⁻¹' B := by
  have hPc := hA.preimage (continuous_subtype_val : Continuous (Subtype.val : U → X))
  apply Set.Subset.antisymm
  · intro x hx
    have hxA : (x : X) ∈ frontier A :=
      continuous_subtype_val.frontier_preimage_subset A hx
    rw [hfront] at hxA
    rcases hxA with hxS | hxB
    · exact False.elim ((hPc.frontier_eq ▸ hx).2 (hS hxS))
    · exact hxB
  · intro x hxB
    have hxF : (x : X) ∈ frontier A := hfront.symm ▸ Or.inr hxB
    rw [hPc.frontier_eq]
    refine ⟨hA.frontier_subset hxF, ?_⟩
    intro hxI
    exact hxF.2 (mem_interior_of_subtype_mem_interior x (hB hxB) hxI)

/-- The literal boundary inclusion has precisely the expected subspace range. -/
theorem range_subtype_inclusion {B U : Set X} (hBU : B ⊆ U) :
    Set.range (Set.inclusion hBU) = (Subtype.val : U → X) ⁻¹' B := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact b.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

/-- The two closed sides associated to a regular closed core give an actual
closed cover, with dense complementary interiors and precisely its frontier
as their intersection. -/
theorem closure_compl_cover {P : Set X}
    (hP : closure (interior P) = P) :
    P ∪ closure Pᶜ = univ ∧
      P ∩ closure Pᶜ = frontier P ∧
      closure (P \ closure Pᶜ) = P ∧
      closure (closure Pᶜ \ P) = closure Pᶜ := by
  have hPc : IsClosed P := hP ▸ isClosed_closure
  have hleft : P \ closure Pᶜ = interior P := by
    rw [sdiff_eq, ← interior_eq_compl_closure_compl]
    exact inter_eq_self_of_subset_right interior_subset
  have hright : closure Pᶜ \ P = Pᶜ := by
    apply Set.Subset.antisymm
    · exact fun _ hx => hx.2
    · exact fun _ hx => ⟨subset_closure hx, hx⟩
  refine ⟨?_, ?_, by rw [hleft, hP], by rw [hright]⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ P
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  · rw [frontier_eq_closure_inter_closure, hPc.closure_eq]

/-- Combined literal closed-cover statement used by the faithful compact core
consumer; no alternative core or replacement boundary is selected. -/
theorem subtype_closed_cover {A U S B : Set X} (hAU : A ⊆ U)
    (hA : closure (interior A) = A) (hfront : frontier A = S ∪ B)
    (hS : (Subtype.val : U → X) ⁻¹' S ⊆
      interior ((Subtype.val : U → X) ⁻¹' A))
    (hB : B ⊆ interior U) :
    let P := (Subtype.val : U → X) ⁻¹' A
    let Q := closure Pᶜ
    P ∪ Q = univ ∧
      P ∩ Q = Set.range (Set.inclusion (hB.trans interior_subset)) ∧
      closure (P \ Q) = P ∧ closure (Q \ P) = Q := by
  dsimp only
  obtain ⟨hc, hm, hl, hr⟩ := closure_compl_cover (subtype_regularClosed hAU hA)
  refine ⟨hc, ?_, hl, hr⟩
  rw [hm, subtype_frontier_eq (hA ▸ isClosed_closure) hfront hS hB,
    range_subtype_inclusion]

end RauzyN4.RelativeRegularClosedCover
