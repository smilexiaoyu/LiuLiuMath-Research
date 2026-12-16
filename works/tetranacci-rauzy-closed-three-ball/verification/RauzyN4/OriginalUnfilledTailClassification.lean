import RauzyN4.OriginalEndResolution

/-! The same finite labels also classify escaping components of EVERY
ORIGINAL compact-obstacle complement, not just the filled convenient cores.
All unlabelled components have compact ambient closure still inside U. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.OriginalUnfilledTails
open OriginalTailNoSplit OriginalComplementComponents OriginalFiniteTails OriginalEndResolution
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X : Type*} [TopologicalSpace X]

theorem component_closed_inside_domain (V : Set X) {x a : X} (hx : x∈V)
    (haV : a∈V) (ha : a∈closure (connectedComponentIn V x)) :
    a∈connectedComponentIn V x := by
  let xx : V := ⟨x,hx⟩
  let aa : V := ⟨a,haV⟩
  have hai : aa∈closure (connectedComponent xx) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change a∈closure (Subtype.val '' connectedComponent xx)
    simpa only [connectedComponentIn_eq_image hx] using ha
  rw [isClosed_connectedComponent.closure_eq] at hai
  rw [connectedComponentIn_eq_image hx]
  exact ⟨aa,hai,rfl⟩

variable [CompactSpace X] [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

theorem exact_unfilled_component (U : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    (K : Set X) (hK : IsCompact K) (hKU : K⊆U) (i : Index U)
    {x : X} (hx : x∈tail U K i) :
    pathComponentIn (U\K) x=tail U K i := by
  have hxK : x∈U\K := ⟨hx.2,connectedComponentIn_subset _ _ hx.1⟩
  rw [original_tail_component_formula U K hU hcU hK.isClosed hKU hxK]
  exact (congrArg (fun V : Set X => V∩U) (connectedComponentIn_eq hx.1)).symm

theorem escaping_component_has_original_label (U : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    [Finite (Index U)] (K : Set X) (hK : IsCompact K) (hKU : K⊆U) {x : X} (hx : x∈U\K)
    (he : (closure (pathComponentIn (U\K) x)∩Uᶜ).Nonempty) :
    ∃i : Index U,pathComponentIn (U\K) x=tail U K i := by
  obtain ⟨a,haP,haU⟩ := he
  have hf := original_tail_component_formula U K hU hcU hK.isClosed hKU hx
  have haC : a∈closure (connectedComponentIn Kᶜ x) :=
    closure_mono (hf.subset.trans inter_subset_left) haP
  have haK : a∈Kᶜ := fun h => haU (hKU h)
  have haComponent := component_closed_inside_domain Kᶜ hx.2 haK haC
  let aa : ↥Uᶜ := ⟨a,haU⟩
  let i : Index U := ConnectedComponents.mk aa
  have haPiece : a∈piece U i := (piece_class U i aa).mpr rfl
  have haRegion := piece_in_region U K hKU i haPiece
  have hc : connectedComponentIn Kᶜ x=region U K i :=
    (connectedComponentIn_eq haComponent).trans (connectedComponentIn_eq haRegion).symm
  exact ⟨i,hf.trans (congrArg (fun V : Set X => V∩U) hc)⟩

theorem escaping_component_unique_label (U : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    [Finite (Index U)] (K : Set X) (hK : IsCompact K) (hKU : K⊆U)
    (b : U) (hsep : separator U hU b⊆K) {x : X} (hx : x∈U\K)
    (he : (closure (pathComponentIn (U\K) x)∩Uᶜ).Nonempty) :
    ∃!i : Index U,pathComponentIn (U\K) x=tail U K i := by
  obtain ⟨i,hi⟩ := escaping_component_has_original_label U hU hcU K hK hKU hx he
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hxi : x∈tail U K i := hi ▸ mem_pathComponentIn_self hx
  have hxj : x∈tail U K j := hj ▸ mem_pathComponentIn_self hx
  exact disjoint_left.mp (regions_disjoint U hU K hKU b hsep hji) hxj.1 hxi.1

/-- This is the original tail alternative, valid for every actual compact K
above the separator: a unique persistent label OR a compact closure in U. -/
theorem original_component_alternative (U : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    [Finite (Index U)] (K : Set X) (hK : IsCompact K) (hKU : K⊆U)
    (b : U) (hsep : separator U hU b⊆K) {x : X} (hx : x∈U\K) :
    (∃!i : Index U,pathComponentIn (U\K) x=tail U K i) ∨
      (IsCompact (closure (pathComponentIn (U\K) x)) ∧ closure (pathComponentIn (U\K) x)⊆U) := by
  by_cases he : (closure (pathComponentIn (U\K) x)∩Uᶜ).Nonempty
  · exact Or.inl (escaping_component_unique_label U hU hcU K hK hKU b hsep hx he)
  · refine Or.inr ⟨isClosed_closure.isCompact,?_⟩
    intro a ha
    by_contra hn
    exact he ⟨a,ha,hn⟩

/-- Exact membership in an end-bearing branch is equivalent to failure of
relative compactness; no polyhedral-ness of the prescribed K is needed. -/
theorem original_component_label_iff_noncompact_closure (U : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    [Finite (Index U)] (K : Set X) (hK : IsCompact K) (hKU : K⊆U)
    (b : U) (hsep : separator U hU b⊆K) {x : X} (hx : x∈U\K) :
    (∃i : Index U,pathComponentIn (U\K) x=tail U K i) ↔
      ¬ closure (pathComponentIn (U\K) x)⊆U := by
  constructor
  · rintro ⟨i,hi⟩ hsub
    obtain ⟨a,ha,hai⟩ := tail_accumulates_original_label U hU hcU K hK hKU b hsep i
    rw [hi] at hsub
    exact piece_subset_complement U i hai (hsub ha)
  · intro hn
    have he : (closure (pathComponentIn (U\K) x)∩Uᶜ).Nonempty := by
      by_contra hem
      apply hn
      intro a ha
      by_contra hna
      exact hem ⟨a,ha,hna⟩
    exact escaping_component_has_original_label U hU hcU K hK hKU hx he

end RauzyN4.OriginalUnfilledTails
