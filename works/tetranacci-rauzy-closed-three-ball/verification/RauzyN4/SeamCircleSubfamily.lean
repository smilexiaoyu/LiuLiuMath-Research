import RauzyN4.PinnedLoopCompatible
import Mathlib.Topology.Connected.Clopen

/-!
Finite seam-circle descent preserves the returning arc as a whole.
A nonempty surviving anchor on the connected arc forces the whole arc
to remain.  Each old connected circle is either retained wholly or
deleted wholly.  Removing the selected circle therefore strictly
reduces the actual finite circle family, not merely a point set.
-/

noncomputable section
open Set Topology Classical

namespace RauzyN4.SeamCircleSubfamily

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {X : Type*} [TopologicalSpace X]

theorem subset_of_connected_meets_clopen
    {D A H : Set X} (hHD : H ⊆ D) (hH : IsPreconnected H)
    (hclopen : IsClopen (((↑) : D → X) ⁻¹' A))
    (hmeets : (H ∩ A).Nonempty) : H ⊆ A := by
  let e : H → D := fun x => ⟨x.val, hHD x.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hA : IsClopen (e ⁻¹' (((↑) : D → X) ⁻¹' A)) := hclopen.preimage he
  letI : PreconnectedSpace H := isPreconnected_iff_preconnectedSpace.mp hH
  obtain ⟨x, hxH, hxA⟩ := hmeets
  have hwhole := isPreconnected_univ.subset_isClopen hA
    (show (univ ∩ e ⁻¹' (((↑) : D → X) ⁻¹' A)).Nonempty from
      ⟨⟨x, hxH⟩, mem_univ _, hxA⟩)
  intro y hy
  exact hwhole (show (⟨y, hy⟩ : H) ∈ univ from mem_univ _)

theorem exists_strict_circle_subfamily
    {D A H : Set X} {C : Set (Set X)}
    (hC : C.Finite) (hcover : D = H ∪ ⋃₀ C)
    (hH : IsPreconnected H) (hconnected : ∀ J ∈ C, IsConnected J)
    (hsub : A ⊆ D) (hclopen : IsClopen (((↑) : D → X) ⁻¹' A))
    (hanchor : (H ∩ A).Nonempty)
    {J : Set X} (hJC : J ∈ C) (hdeleted : Disjoint A J) :
    ∃ C' : Set (Set X), C'.Finite ∧ C' ⊂ C ∧ C'.ncard < C.ncard ∧
      J ∉ C' ∧ A = H ∪ ⋃₀ C' := by
  classical
  let C' : Set (Set X) := {L | L ∈ C ∧ L ⊆ A}
  have hC'C : C' ⊆ C := fun L hL => hL.1
  have hC' : C'.Finite := hC.subset hC'C
  have hJout : J ∉ C' := by
    intro hJ
    obtain ⟨x, hx⟩ := (hconnected J hJC).nonempty
    exact disjoint_left.mp hdeleted (hJ.2 hx) hx
  have hstrict : C' ⊂ C := ssubset_iff_subset_ne.mpr ⟨hC'C, by
    intro heq
    exact hJout (heq.symm ▸ hJC)⟩
  have hHD : H ⊆ D := subset_union_left.trans hcover.symm.subset
  have hHA : H ⊆ A := subset_of_connected_meets_clopen hHD hH hclopen hanchor
  refine ⟨C', hC', hstrict, Set.ncard_lt_ncard hstrict hC, hJout, ?_⟩
  apply Subset.antisymm
  · intro x hxA
    rcases hcover.subset (hsub hxA) with hxH | hxC
    · exact Or.inl hxH
    · obtain ⟨L, hLC, hxL⟩ := mem_sUnion.mp hxC
      have hLD : L ⊆ D := fun z hz => hcover.symm.subset
        (Or.inr (mem_sUnion.mpr ⟨L, hLC, hz⟩))
      have hLA : L ⊆ A := subset_of_connected_meets_clopen hLD
        (hconnected L hLC).isPreconnected hclopen ⟨x, hxL, hxA⟩
      exact Or.inr (mem_sUnion.mpr ⟨L, ⟨hLC, hLA⟩, hxL⟩)
  · rintro x (hxH | hxC')
    · exact hHA hxH
    · obtain ⟨L, hLC', hxL⟩ := mem_sUnion.mp hxC'
      exact hLC'.2 hxL

end RauzyN4.SeamCircleSubfamily
