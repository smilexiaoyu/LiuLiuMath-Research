import RauzyN4.OriginalTailNoSplit

/-! The literal region between two strictly nested regular open sets.
Its entire boundary is exactly the two original frontiers. No product
structure or surface-genus assumption enters this proof. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.NestedRegionLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {X:Type*} [TopologicalSpace X]

def layer (A B:Set X) : Set X := closure A \ B

theorem layer_closed (A B:Set X) (hB:IsOpen B) : IsClosed (layer A B) :=
  isClosed_closure.sdiff hB

theorem layer_interior (A B:Set X) (hA:interior (closure A)=A) :
    interior (layer A B)=A \ closure B := by
  rw [layer,sdiff_eq,interior_inter,hA,interior_compl]
  rfl

theorem layer_regular (A B:Set X) (hAo:IsOpen A) (hBo:IsOpen B)
    (hA:interior (closure A)=A) (hB:interior (closure B)=B)
    (hBA:closure B⊆A) : closure (interior (layer A B))=layer A B := by
  apply Subset.antisymm (closure_minimal interior_subset (layer_closed A B hBo))
  intro x hx
  rw [layer_interior A B hA]
  by_cases hxB:x∈closure B
  · have hc:x∈closure ((closure B)ᶜ) := by
      rw [closure_compl,hB]
      exact hx.2
    exact hAo.inter_closure ⟨hBA hxB,hc⟩
  · have hh: x∈closure (((closure B)ᶜ)∩A) :=
      isClosed_closure.isOpen_compl.inter_closure ⟨hxB,hx.1⟩
    simpa only [inter_comm,sdiff_eq] using hh

theorem layer_frontier (A B:Set X) (hAo:IsOpen A) (hBo:IsOpen B)
    (hA:interior (closure A)=A) (hBA:closure B⊆A) :
    frontier (layer A B)=frontier A∪frontier B := by
  rw [(layer_closed A B hBo).frontier_eq,layer_interior A B hA,
    frontier,hAo.interior_eq,frontier,hBo.interior_eq]
  ext x
  constructor
  · rintro ⟨⟨hxA,hxB⟩,hn⟩
    by_cases ha:x∈A
    · exact Or.inr ⟨by by_contra hc;exact hn ⟨ha,hc⟩,hxB⟩
    · exact Or.inl ⟨hxA,ha⟩
  · rintro (⟨hc,ha⟩|⟨hc,hb⟩)
    · exact ⟨⟨hc,fun hb=>ha (hBA (subset_closure hb))⟩,fun h=>ha h.1⟩
    · exact ⟨⟨subset_closure (hBA hc),hb⟩,fun h=>h.2 hc⟩

theorem layer_frontiers_disjoint (A B:Set X) (hAo:IsOpen A) (hBA:closure B⊆A) :
    Disjoint (frontier A) (frontier B) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hx.2 (hAo.interior_eq.symm ▸ hBA hy.1)

theorem layer_compact [CompactSpace X] (A B:Set X) (hB:IsOpen B) : IsCompact (layer A B) :=
  (layer_closed A B hB).isCompact

/-- An intermediate marked surface splits the ORIGINAL layer by literal
union, and the two sublayers meet along exactly that same surface. -/
theorem layer_union (A B C:Set X) (hCB:closure C⊆B) (hBA:closure B⊆A) :
    layer A C=layer A B∪layer B C := by
  ext x
  constructor
  · rintro ⟨ha,hc⟩
    by_cases hb:x∈B
    · exact Or.inr ⟨subset_closure hb,hc⟩
    · exact Or.inl ⟨ha,hb⟩
  · rintro (⟨ha,hb⟩|⟨hb,hc⟩)
    · exact ⟨ha,fun hc=>hb (hCB (subset_closure hc))⟩
    · exact ⟨subset_closure (hBA hb),hc⟩

theorem layer_inter (A B C:Set X) (hBo:IsOpen B)
    (hCB:closure C⊆B) (hBA:closure B⊆A) :
    layer A B∩layer B C=frontier B := by
  rw [frontier,hBo.interior_eq]
  ext x
  constructor
  · rintro ⟨ha,hb⟩;exact ⟨hb.1,ha.2⟩
  · rintro ⟨hb,hnb⟩
    exact ⟨⟨subset_closure (hBA hb),hnb⟩,⟨hb,fun hc=>hnb (hCB (subset_closure hc))⟩⟩

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

theorem layer_interior_pathConnected (A B:Set X) (hAo:IsOpen A)
    (hAc:IsPathConnected A) (hBc:IsPathConnected (closure B)ᶜ)
    (hA:interior (closure A)=A) (hBA:closure B⊆A)
    (hne:(A \ closure B).Nonempty) : IsPathConnected (interior (layer A B)) := by
  rw [layer_interior A B hA]
  apply isPathConnected_iff.mpr
  refine ⟨hne,?_⟩
  intro x hx y hy
  have hj := OriginalTailNoSplit.joined_outside_disjoint_union Aᶜ (closure B)
    hAo.isClosed_compl isClosed_closure
    (disjoint_left.mpr (fun z hz hb=>hz (hBA hb))) x y
    (by simpa only [compl_compl] using hAc.joinedIn x hx.1 y hy.1)
    (hBc.joinedIn x hx.2 y hy.2)
  simpa only [compl_union,compl_compl,sdiff_eq] using hj

end RauzyN4.NestedRegionLayer
