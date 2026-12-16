import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Choose

/-!
Research candidate; native elaboration and foundation audit are pending.

Finite compact sets which are disjoint within each color admit ambient
open neighborhoods with the same disjointness and with any prescribed
open upper bounds. Compact separation is applied to the union of the
other compact sets of the same color. No separation between different
colors is required.
-/

noncomputable section
open Set Topology

namespace RauzyN4.BingFiniteColoredCompactOpenSeparation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Pay ambient open separation for a finite colored compact family. -/
theorem exists_same_color_disjoint_open_refinement
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι κ : Type*} [Finite ι] (color : ι → κ)
    (C : ι → Set X) (hC : ∀ i, IsCompact (C i))
    (hCdis : ∀ i j, i ≠ j → color i = color j → Disjoint (C i) (C j))
    (Omega : ι → Set X) (hOmega : ∀ i, IsOpen (Omega i))
    (hCOmega : ∀ i, C i ⊆ Omega i) :
    ∃ V : ι → Set X,
      (∀ i, IsOpen (V i)) ∧ (∀ i, C i ⊆ V i) ∧
      (∀ i, V i ⊆ Omega i) ∧
      ∀ i j, i ≠ j → color i = color j → Disjoint (V i) (V j) := by
  classical
  let D : ι → Set X := fun i =>
    ⋃ j : {j : ι // j ≠ i ∧ color j = color i}, C j.1
  have hD (i : ι) : IsCompact (D i) :=
    isCompact_iUnion fun j : {j : ι // j ≠ i ∧ color j = color i} => hC j.1
  have hCD (i : ι) : Disjoint (C i) (D i) := by
    apply disjoint_left.mpr
    intro x hxC hxD
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxD
    exact disjoint_left.mp
      (hCdis i j.1 (Ne.symm j.property.1) j.property.2.symm) hxC hxj
  have hsep (i : ι) : ∃ A B : Set X,
      IsOpen A ∧ IsOpen B ∧ C i ⊆ A ∧ D i ⊆ B ∧ Disjoint A B :=
    SeparatedNhds.of_isCompact_isCompact (hC i) (hD i) (hCD i)
  choose A B hA hB hCA hDB hAB using hsep
  let V : ι → Set X := fun i =>
    Omega i ∩ (A i ∩ ⋂ j : {j : ι // j ≠ i ∧ color j = color i}, B j.1)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hOmega i).inter ((hA i).inter
      (isOpen_iInter_of_finite
        fun j : {j : ι // j ≠ i ∧ color j = color i} => hB j.1))
  · intro i x hx
    refine ⟨hCOmega i hx, hCA i hx, mem_iInter.mpr ?_⟩
    intro j
    apply hDB j.1
    exact mem_iUnion.mpr ⟨⟨i, Ne.symm j.property.1, j.property.2.symm⟩, hx⟩
  · intro i
    exact inter_subset_left
  · intro i j hij hcij
    exact (hAB i).mono
      (fun x hx => hx.2.1)
      (fun x hx => mem_iInter.mp hx.2.2 ⟨i, hij, hcij⟩)

end RauzyN4.BingFiniteColoredCompactOpenSeparation
