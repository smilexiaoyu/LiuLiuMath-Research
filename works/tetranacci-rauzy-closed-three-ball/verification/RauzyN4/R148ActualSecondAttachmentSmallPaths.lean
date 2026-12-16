import RauzyN4.R148ActualSecondMacroPredecessorFiltering
import RauzyN4.R148SecondReturnCarrierModels
import RauzyN4.ParentContinua
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas

/-!
Uniform small paths in the complete closed second-macro attachment of the
actual full predecessor predicate. The twenty-four whole contact identities
are used literally; every returned path stays in that actual attachment.
The same conclusion is proved separately for attachment to each new cell.
No open-port, loop-filling, or all-macro statement is asserted.

Staging candidate: native compilation belongs to the root agent.
-/

noncomputable section
open Set Filter Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondAttachmentSmallPaths

open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroFirstCrossContacts
open R148ActualSecondMacroSecondCrossContacts
open R148ActualSecondMacroCompleteContactAtlas
open R148ActualSecondMacroPredecessorFiltering
open R148SecondReturnCarrierModels
open R148FullReturnContactNormalization
open R148MacroReturnContactModels
open R148ActualCofinalStoppingCores

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/- A finite compact union has the quotient topology from the disjoint union
of its entire member subspaces. No intersection-connectedness is required. -/
private theorem finite_compact_union_locallyPathConnected
    {X : Type*} {ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (C : ι → Set X) (hc : ∀ i, IsCompact (C i))
    (hl : ∀ i, LocallyPathConnectedSpace ↥(C i)) :
    LocallyPathConnectedSpace ↥(⋃ i, C i) := by
  classical
  letI : ∀ i, CompactSpace ↥(C i) :=
    fun i => isCompact_iff_compactSpace.mp (hc i)
  letI : ∀ i, LocallyPathConnectedSpace ↥(C i) := hl
  let f : (Σ i, ↥(C i)) → ↥(⋃ i, C i) :=
    fun z => ⟨z.2.val, mem_iUnion.mpr ⟨z.1, z.2.property⟩⟩
  have hv : Continuous (fun z : Σ i, ↥(C i) => z.2.val) :=
    continuous_sigma fun _ => continuous_subtype_val
  have hf : Continuous f := hv.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact ⟨⟨i, ⟨x.val, hi⟩⟩, rfl⟩
  exact (Topology.IsQuotientMap.of_surjective_continuous hs hf).locallyPathConnectedSpace

private theorem compact_binary_union_locallyPathConnected
    {X : Type*} [TopologicalSpace X] [T2Space X] (A B : Set X)
    (hAc : IsCompact A) (hBc : IsCompact B)
    (hAl : LocallyPathConnectedSpace ↥A)
    (hBl : LocallyPathConnectedSpace ↥B) :
    LocallyPathConnectedSpace ↥(A ∪ B) := by
  let C : Fin 2 → Set X := ![A, B]
  have he : (⋃ i : Fin 2, C i) = A ∪ B := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨0, hx⟩
      · exact mem_iUnion.mpr ⟨1, hx⟩
  rw [← he]
  apply finite_compact_union_locallyPathConnected C
  · intro i
    fin_cases i
    · exact hAc
    · exact hBc
  · intro i
    fin_cases i
    · exact hAl
    · exact hBl

private theorem image_locallyPathConnected {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) (S : Set X) (hS : LocallyPathConnectedSpace ↥S) :
    LocallyPathConnectedSpace ↥(e '' S) := by
  letI : LocallyPathConnectedSpace ↥S := hS
  exact (e.image S).isQuotientMap.locallyPathConnectedSpace

private theorem planeRoot_locallyPathConnected (r : Fin 12) :
    LocallyPathConnectedSpace ↥(planeRoot r) := by
  letI : LocallyPathConnectedSpace ↥(rootContact r) :=
    rootContact_locallyPathConnectedSpace r
  exact (rootPlaneHomeomorph r).isQuotientMap.locallyPathConnectedSpace

private def parentPlaneHomeomorph (p : Coloured.Common.OccurrenceData.ParentId) :
    ↥(Coloured.Common.Parents.K p) ≃ₜ ↥(planeParent p) where
  toFun x := ⟨⟨(x : R4), Coloured.Common.Parents.K_plane p x.property⟩, x.property⟩
  invFun x := ⟨((x : stablePlane) : R4), x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem planeParent_compact (p : Coloured.Common.OccurrenceData.ParentId) :
    IsCompact (planeParent p) := by
  letI : CompactSpace ↥(Coloured.Common.Parents.K p) :=
    isCompact_iff_compactSpace.mp (Coloured.Common.Parents.K_compact p)
  exact isCompact_iff_compactSpace.mpr (parentPlaneHomeomorph p).compactSpace

private theorem planeParent_locallyPathConnected
    (p : Coloured.Common.OccurrenceData.ParentId) :
    LocallyPathConnectedSpace ↥(planeParent p) := by
  letI : LocallyPathConnectedSpace ↥(Coloured.Common.Parents.K p) :=
    Coloured.Common.Parents.original_parents_locallyPathConnected p
  exact (parentPlaneHomeomorph p).isQuotientMap.locallyPathConnectedSpace

private theorem balancedCarrier_locallyPathConnected (q : Z4) :
    LocallyPathConnectedSpace ↥(secondBalancedPointCarrier q) := by
  letI : Subsingleton ↥(secondBalancedPointCarrier q) := ⟨by
    intro x y
    apply Subtype.ext
    apply Subtype.ext
    have hx := x.property
    have hy := y.property
    change ((x : stablePlane) : R4) ∈ ({balancedPoint q} : Set R4) at hx
    change ((y : stablePlane) : R4) ∈ ({balancedPoint q} : Set R4) at hy
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm⟩
  infer_instance

private theorem return21_zero_locallyPathConnected :
    LocallyPathConnectedSpace ↥(returnOverlap 21 0) := by
  rw [return21_zero_whole_parent8]
  exact planeParent_locallyPathConnected 8

private theorem return21_one_locallyPathConnected :
    LocallyPathConnectedSpace ↥(returnOverlap 21 1) := by
  rw [return21_one_whole_two_parents]
  exact compact_binary_union_locallyPathConnected _ _
    (planeParent_compact 9) (planeParent_compact 21)
    (planeParent_locallyPathConnected 9) (planeParent_locallyPathConnected 21)

private theorem return24_zero_locallyPathConnected :
    LocallyPathConnectedSpace ↥(returnOverlap 24 0) := by
  rw [return24_zero_whole_singleton]
  infer_instance

private theorem return24_one_locallyPathConnected :
    LocallyPathConnectedSpace ↥(returnOverlap 24 1) := by
  rw [return24_one_whole_parent12]
  exact planeParent_locallyPathConnected 12

private theorem return31_zero_locallyPathConnected :
    LocallyPathConnectedSpace ↥(returnOverlap 31 0) := by
  rw [return31_zero_whole_parent24]
  exact planeParent_locallyPathConnected 24

private theorem return36_zero_locallyPathConnected :
    LocallyPathConnectedSpace ↥(returnOverlap 36 0) := by
  rw [return36_zero_whole_singleton]
  infer_instance

private theorem new0_model_locallyPathConnected (k : Fin 12) :
    LocallyPathConnectedSpace ↥(secondNew0OldModel k) := by
  fin_cases k
  · exact image_locallyPathConnected (wordHomeomorph (word (secondOldCell 0))) _
      (planeRoot_locallyPathConnected 9)
  · exact image_locallyPathConnected (wordHomeomorph (word (secondOldCell 1))) _
      (balancedCarrier_locallyPathConnected (Coloured.Kernel.carryVector 27))
  · exact image_locallyPathConnected (wordHomeomorph (word (secondOldCell 2))) _
      (planeRoot_locallyPathConnected 5)
  · exact image_locallyPathConnected (wordHomeomorph (word secondMacroNew0)) _
      return21_zero_locallyPathConnected
  · exact image_locallyPathConnected (wordHomeomorph (word secondMacroNew0)) _
      return21_one_locallyPathConnected
  · exact image_locallyPathConnected (wordHomeomorph (word (secondOldCell 5))) _
      (planeRoot_locallyPathConnected 4)
  · exact image_locallyPathConnected (wordHomeomorph (word secondMacroNew0)) _
      return24_zero_locallyPathConnected
  · exact image_locallyPathConnected (wordHomeomorph (word secondMacroNew0)) _
      return24_one_locallyPathConnected
  · exact image_locallyPathConnected (wordHomeomorph (word (secondOldCell 8))) _
      (balancedCarrier_locallyPathConnected (Coloured.Kernel.carryVector 6))
  · exact image_locallyPathConnected (wordHomeomorph (word secondMacroNew0)) _
      return31_zero_locallyPathConnected
  · change LocallyPathConnectedSpace ↥(∅ : Set stablePlane)
    infer_instance
  · exact image_locallyPathConnected (wordHomeomorph (word (secondOldCell 11))) _
      (planeRoot_locallyPathConnected 1)

private theorem new1_model_locallyPathConnected (k : Fin 12) :
    LocallyPathConnectedSpace ↥(secondNew1OldModel k) := by
  fin_cases k
  · change LocallyPathConnectedSpace ↥(∅ : Set stablePlane)
    infer_instance
  · change LocallyPathConnectedSpace ↥(∅ : Set stablePlane)
    infer_instance
  · exact image_locallyPathConnected (wordHomeomorph (word (secondCutCell 3))) _
      (balancedCarrier_locallyPathConnected (Coloured.Kernel.carryVector 27))
  · change LocallyPathConnectedSpace ↥(∅ : Set stablePlane)
    infer_instance
  · change LocallyPathConnectedSpace ↥(∅ : Set stablePlane)
    infer_instance
  · change LocallyPathConnectedSpace ↥(∅ : Set stablePlane)
    infer_instance
  · change LocallyPathConnectedSpace ↥(∅ : Set stablePlane)
    infer_instance
  · change LocallyPathConnectedSpace ↥(∅ : Set stablePlane)
    infer_instance
  · exact image_locallyPathConnected (wordHomeomorph (word (secondCutCell 10))) _
      (planeRoot_locallyPathConnected 5)
  · exact image_locallyPathConnected (wordHomeomorph (word secondMacroNew1)) _
      return21_zero_locallyPathConnected
  · exact image_locallyPathConnected (wordHomeomorph (word secondMacroNew1)) _
      return36_zero_locallyPathConnected
  · exact image_locallyPathConnected (wordHomeomorph (word (secondCutCell 13))) _
      (planeRoot_locallyPathConnected 4)

private theorem cross_model_locallyPathConnected (i : Fin 2) (k : Fin 12) :
    LocallyPathConnectedSpace ↥(secondCrossModel i k) := by
  fin_cases i
  · exact new0_model_locallyPathConnected k
  · exact new1_model_locallyPathConnected k

private theorem cross_model_compact (i : Fin 2) (k : Fin 12) :
    IsCompact (secondCrossModel i k) := by
  rw [← second_all_old_whole_contacts i k]
  exact (whole_planeCell_isCompact _).inter_right (whole_planeCell_isCompact _).isClosed

/- The per-cell attachment also uses the FULL actual predecessor predicate.
The twelve-old equality is applied only after restriction to the new support. -/
private theorem cell_attachment_eq_atlas (i : Fin 2) :
    actualSecondPredecessorUnion ∩ planeCell (secondNewCell i) =
      ⋃ k : Fin 12, secondCrossModel i k := by
  have hi : planeCell (secondNewCell i) ⊆ secondNewSupport := by
    rw [second_new_support_eq_two_whole_cells]
    intro x hx
    exact mem_iUnion.mpr ⟨i, hx⟩
  have he : actualSecondPredecessorUnion ∩ planeCell (secondNewCell i) =
      secondOldSupport ∩ planeCell (secondNewCell i) := by
    ext x
    constructor
    · rintro ⟨hp, hn⟩
      have hx : x ∈ secondWhole12Attachment := by
        rw [← actual_full_predecessor_attachment_eq_twelve_old]
        exact ⟨hp, hi hn⟩
      exact ⟨hx.1, hn⟩
    · rintro ⟨ho, hn⟩
      have hx : x ∈ actualSecondPredecessorAttachment := by
        rw [actual_full_predecessor_attachment_eq_twelve_old]
        exact ⟨ho, hi hn⟩
      exact ⟨hx.1, hn⟩
  rw [he]
  ext x
  constructor
  · rintro ⟨ho, hn⟩
    rw [second_old_support_eq_twelve_whole_cells] at ho
    obtain ⟨k, hk⟩ := mem_iUnion.mp ho
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [← second_all_old_whole_contacts i k]
    exact ⟨hn, hk⟩
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rw [← second_all_old_whole_contacts i k] at hk
    refine ⟨?_, hk.1⟩
    rw [second_old_support_eq_twelve_whole_cells]
    exact mem_iUnion.mpr ⟨k, hk.2⟩

private theorem compact_set_uniform_small_paths (S : Set stablePlane)
    (hc : IsCompact S) (hl : LocallyPathConnectedSpace ↥S) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, dist x y < δ →
      ∃ p : Path x y, ∀ t, p t ∈ S ∧ dist (p t) x < ε := by
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  letI : LocallyPathConnectedSpace ↥S := hl
  intro ε hε
  obtain ⟨δ, hδ, hpath⟩ := compact_locallyPathConnected_uniform_paths (X := ↥S) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  let a : ↥S := ⟨x, hx⟩
  let b : ↥S := ⟨y, hy⟩
  obtain ⟨p, hp⟩ := hpath a b hxy
  refine ⟨p.map continuous_subtype_val, ?_⟩
  intro t
  exact ⟨(p t).property, hp t⟩

/-- The literal full-predicate closed attachment is compact and locally
path connected. No LPC or contact model is supplied by a caller. -/
theorem actual_second_attachment_compact_locallyPathConnected :
    IsCompact actualSecondPredecessorAttachment ∧
      LocallyPathConnectedSpace ↥actualSecondPredecessorAttachment := by
  rw [actual_full_predecessor_attachment_eq_complete_contact_atlas]
  have hc (i : Fin 2) : IsCompact (⋃ k : Fin 12, secondCrossModel i k) :=
    isCompact_iUnion (cross_model_compact i)
  have hl (i : Fin 2) :
      LocallyPathConnectedSpace ↥(⋃ k : Fin 12, secondCrossModel i k) :=
    finite_compact_union_locallyPathConnected _
      (cross_model_compact i) (cross_model_locallyPathConnected i)
  exact ⟨isCompact_iUnion hc, finite_compact_union_locallyPathConnected _ hc hl⟩

/-- Delta precedes both arbitrary attachment endpoints; the entire path
remains in the full actual closed attachment and the prescribed ball. -/
theorem actual_second_attachment_uniform_small_paths :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ actualSecondPredecessorAttachment,
      ∀ y ∈ actualSecondPredecessorAttachment, dist x y < δ →
        ∃ p : Path x y, ∀ t, p t ∈ actualSecondPredecessorAttachment ∧
          dist (p t) x < ε :=
  compact_set_uniform_small_paths _
    actual_second_attachment_compact_locallyPathConnected.1
    actual_second_attachment_compact_locallyPathConnected.2

/-- Attachment to each single actual new cell has the same complete
closed-set local topology, with the full predecessor union retained. -/
theorem actual_second_cell_attachment_compact_locallyPathConnected (i : Fin 2) :
    IsCompact (actualSecondPredecessorUnion ∩ planeCell (secondNewCell i)) ∧
      LocallyPathConnectedSpace
        ↥(actualSecondPredecessorUnion ∩ planeCell (secondNewCell i)) := by
  rw [cell_attachment_eq_atlas i]
  exact ⟨isCompact_iUnion (cross_model_compact i),
    finite_compact_union_locallyPathConnected _
      (cross_model_compact i) (cross_model_locallyPathConnected i)⟩

/-- The replacement path stays in the same new cell AND the full actual
predecessor union, at every parameter; delta is uniform over all endpoints. -/
theorem actual_second_cell_attachment_uniform_small_paths (i : Fin 2) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ actualSecondPredecessorUnion ∩ planeCell (secondNewCell i),
      ∀ y ∈ actualSecondPredecessorUnion ∩ planeCell (secondNewCell i),
      dist x y < δ → ∃ p : Path x y,
        ∀ t, p t ∈ actualSecondPredecessorUnion ∩ planeCell (secondNewCell i) ∧
          dist (p t) x < ε :=
  compact_set_uniform_small_paths _
    (actual_second_cell_attachment_compact_locallyPathConnected i).1
    (actual_second_cell_attachment_compact_locallyPathConnected i).2

end RauzyN4.R148ActualSecondAttachmentSmallPaths
