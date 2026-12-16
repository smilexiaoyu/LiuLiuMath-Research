import RauzyN4.R148NestedCircleSides
import RauzyN4.R148CrosscutComponentBound
import RauzyN4.R148CrosscutCirclePair

/-! The accepted AY partition argument with its actual replacement curves exposed.
This API refinement retains prescribed circle parametrizations; it does not
assume the new domains. A genuine one-sided crosscut gives two actual Jordan child domains.
Both new components are constructed, their union exhausts the parent with
the crosscut deleted, and their closures meet in exactly that whole crosscut.
No child is declared a disk and no shrinking-mesh theorem is assumed. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148PrescribedCrosscutPartition
open R148NestedCircleSides R148CrosscutComponentBound R148CrosscutCirclePair
open R148BoundaryCircleComponentBound
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

private theorem interior_point {a b : BoundarySpace} (η : Path a b)
    (hη : IsClosedEmbedding η) : ∃ x ∈ range η, x ∉ ({a,b} : Set BoundarySpace) := by
  let t : unitInterval := ⟨1/2,by norm_num⟩
  refine ⟨η t,mem_range_self t,?_⟩
  rintro (h | h)
  · have he := congrArg Subtype.val (hη.injective (h.trans η.source.symm))
    norm_num [t] at he
  · have he := congrArg Subtype.val (hη.injective (h.trans η.target.symm))
    norm_num [t] at he

private theorem forced_outside (I I' O' : Set BoundarySpace)
    (hI : _root_.IsPreconnected I) (hi : IsOpen I') (ho : IsOpen O')
    (hdis : Disjoint I' O') (hsub : I ⊆ I' ∪ O')
    (hcl : closure I' = O'ᶜ) (k : BoundarySpace) (hk : k ∈ closure I)
    (hko : k ∈ O') : I ⊆ O' := by
  rcases hI.subset_or_subset hi ho hdis hsub with h | h
  · have hn := closure_mono h hk
    rw [hcl] at hn
    exact False.elim (hn hko)
  · exact h

/-- Literal finite subdivision of the original side. The inner sides of
both replacement circles are derived, not supplied as unknown cells. -/
theorem crosscut_partitions_prescribed (J : C(loopCircle,BoundarySpace)) (hJ : IsClosedEmbedding J)
    (V W : Set BoundarySpace) (hVc : IsPathConnected V) (hWc : IsPathConnected W)
    (hcov : V ∪ W = (range J)ᶜ) (hFV : frontier V = range J)
    (hFW : frontier W = range J) (hclV : closure V = Wᶜ) (hclW : closure W = Vᶜ)
    (q : BoundarySpace) (hq : q ∈ W)
    (a b : BoundarySpace) (ha : a ∈ range J) (hb : b ∈ range J) (hab : a ≠ b)
    (η : Path a b) (hη : IsClosedEmbedding η)
    (hηV : range η ⊆ closure V) (hηC : range η ∩ range J = {a,b})
    (α : Path a b) (β : Path b a) (J₀ J₁ : C(loopCircle,BoundarySpace))
    (hα : IsClosedEmbedding α) (hβ : IsClosedEmbedding β)
    (habcov : range α ∪ range β = range J) (habmeet : range α ∩ range β = {a,b})
    (hJ₀ : IsClosedEmbedding J₀) (hJ₁ : IsClosedEmbedding J₁)
    (hr₀ : range J₀ = range η ∪ range β) (hr₁ : range J₁ = range α ∪ range η)
    (hun : range J₀ ∪ range J₁ = range J ∪ range η)
    (hint : range J₀ ∩ range J₁ = range η) :
    ∃ V₀ V₁ : Set BoundarySpace,
      IsOpen V₀ ∧ IsOpen V₁ ∧ IsPathConnected V₀ ∧ IsPathConnected V₁ ∧
      Disjoint V₀ V₁ ∧ V₀ ⊆ V ∧ V₁ ⊆ V ∧
      V \ range η = V₀ ∪ V₁ ∧
      frontier V₀ = range J₀ ∧ frontier V₁ = range J₁ ∧
      closure V₀ ∪ closure V₁ = closure V ∧
      closure V₀ ∩ closure V₁ = range η := by
  have hCV : range J ⊆ closure V := hFV.symm ▸ frontier_subset_closure
  have hCW : range J ⊆ closure W := hFW.symm ▸ frontier_subset_closure
  have hVsafe : V ⊆ (range J)ᶜ := subset_union_left.trans hcov.subset
  have hαC : range α ⊆ range J := subset_union_left.trans habcov.subset
  have hβC : range β ⊆ range J := subset_union_right.trans habcov.subset
  have h0in : range J₀ ⊆ closure V := by rw [hr₀]; exact union_subset hηV (hβC.trans hCV)
  have h1in : range J₁ ⊆ closure V := by rw [hr₁]; exact union_subset (hαC.trans hCV) hηV
  have hE0 : range η ⊆ range J₀ := by rw [hr₀]; exact subset_union_left
  have hE1 : range η ⊆ range J₁ := by rw [hr₁]; exact subset_union_right
  obtain ⟨I₀,O₀,r₀,hi₀eq,ho₀eq,hi₀,ho₀,hr₀I,hq₀,hic₀,hoc₀,hd₀,hcov₀,hfi₀,hfo₀,
    hcli₀,hclo₀,hi₀V,hWO₀,hclWO₀⟩ := nested_sides J₀ hJ₀ V W hWc hclV hclW h0in q hq
  obtain ⟨I₁,O₁,r₁,hi₁eq,ho₁eq,hi₁,ho₁,hr₁I,hq₁,hic₁,hoc₁,hd₁,hcov₁,hfi₁,hfo₁,
    hcli₁,hclo₁,hi₁V,hWO₁,hclWO₁⟩ := nested_sides J₁ hJ₁ V W hWc hclV hclW h1in q hq
  have hisafe₀ : I₀ ⊆ (range J ∪ range η)ᶜ := by
    intro x hx he
    rcases he with hC | hE
    · exact hVsafe (hi₀V hx) hC
    · exact (hcov₀.subset (Or.inl hx)) (hE0 hE)
  have hisafe₁ : I₁ ⊆ (range J ∪ range η)ᶜ := by
    intro x hx he
    rcases he with hC | hE
    · exact hVsafe (hi₁V hx) hC
    · exact (hcov₁.subset (Or.inl hx)) (hE1 hE)
  have hi₀safe₁ : I₀ ⊆ (range J₁)ᶜ :=
    hisafe₀.trans (compl_subset_compl.mpr (subset_union_right.trans hun.subset))
  have hi₁safe₀ : I₁ ⊆ (range J₀)ᶜ :=
    hisafe₁.trans (compl_subset_compl.mpr (subset_union_left.trans hun.subset))
  obtain ⟨k₀,hk₀B,hk₀ends⟩ := interior_point β hβ
  have hk₀end : k₀ ∉ ({a,b} : Set BoundarySpace) := by simpa only [pair_comm] using hk₀ends
  have hk₀C : k₀ ∈ range J := hβC hk₀B
  have hk₀not₁ : k₀ ∉ range J₁ := by
    rw [hr₁]
    rintro (hA | hE)
    · exact hk₀end (habmeet.subset ⟨hA,hk₀B⟩)
    · exact hk₀end (hηC.subset ⟨hE,hk₀C⟩)
  have hk₀front : k₀ ∈ frontier I₀ := hfi₀.symm ▸ (hr₀.symm ▸ Or.inr hk₀B)
  have hi₀O₁ : I₀ ⊆ O₁ := forced_outside I₀ I₁ O₁ hic₀.isConnected.isPreconnected
    hi₁ ho₁ hd₁ (hi₀safe₁.trans hcov₁.symm.subset) hcli₁ k₀
      (frontier_subset_closure hk₀front) (hclWO₁ ⟨hCW hk₀C,hk₀not₁⟩)
  obtain ⟨k₁,hk₁A,hk₁end⟩ := interior_point α hα
  have hk₁C : k₁ ∈ range J := hαC hk₁A
  have hk₁not₀ : k₁ ∉ range J₀ := by
    rw [hr₀]
    rintro (hE | hB)
    · exact hk₁end (hηC.subset ⟨hE,hk₁C⟩)
    · exact hk₁end (habmeet.subset ⟨hk₁A,hB⟩)
  have hk₁front : k₁ ∈ frontier I₁ := hfi₁.symm ▸ (hr₁.symm ▸ Or.inl hk₁A)
  have hi₁O₀ : I₁ ⊆ O₀ := forced_outside I₁ I₀ O₀ hic₁.isConnected.isPreconnected
    hi₀ ho₀ hd₀ (hi₁safe₀.trans hcov₀.symm.subset) hcli₀ k₁
      (frontier_subset_closure hk₁front) (hclWO₀ ⟨hCW hk₁C,hk₁not₀⟩)
  have hdis : Disjoint I₀ I₁ := disjoint_left.mpr
    (fun x hx₀ hx₁ => disjoint_left.mp hd₁ hx₁ (hi₀O₁ hx₀))
  have hi₀res : I₀ ⊆ V \ range η := fun x hx =>
    ⟨hi₀V hx,fun hE => hisafe₀ hx (Or.inr hE)⟩
  have hi₁res : I₁ ⊆ V \ range η := fun x hx =>
    ⟨hi₁V hx,fun hE => hisafe₁ hx (Or.inr hE)⟩
  have hpart : V \ range η = I₀ ∪ I₁ := by
    apply Subset.antisymm _ (union_subset hi₀res hi₁res)
    intro x hx
    rcases crosscut_three_points (range J) V (isCompact_range J.continuous).isClosed
      hVc hVsafe a b hab η hη hηC r₀ r₁ x (hi₀res hr₀I) (hi₁res hr₁I) hx with h | h | h
    · have hr₁₀ : r₁ ∈ I₀ := by
        rw [hi₀eq]
        exact JoinedIn.target_component (h.mono
          (compl_subset_compl.mpr (subset_union_left.trans hun.subset)))
      exact False.elim (disjoint_left.mp hdis hr₁₀ hr₁I)
    · apply Or.inl
      rw [hi₀eq]
      exact JoinedIn.target_component (h.mono
        (compl_subset_compl.mpr (subset_union_left.trans hun.subset)))
    · apply Or.inr
      rw [hi₁eq]
      exact JoinedIn.target_component (h.mono
        (compl_subset_compl.mpr (subset_union_right.trans hun.subset)))
  have hc₀ : range J₀ ⊆ closure I₀ := hfi₀.symm ▸ frontier_subset_closure
  have hc₁ : range J₁ ⊆ closure I₁ := hfi₁.symm ▸ frontier_subset_closure
  have hclunion : closure I₀ ∪ closure I₁ = closure V := by
    apply Subset.antisymm (union_subset (closure_mono hi₀V) (closure_mono hi₁V))
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro x hx
    by_cases hxE : x ∈ range η
    · exact Or.inl (hc₀ (hE0 hxE))
    · rcases hpart.subset ⟨hx,hxE⟩ with h | h
      · exact Or.inl (subset_closure h)
      · exact Or.inr (subset_closure h)
  have hclinter : closure I₀ ∩ closure I₁ = range η := by
    have hback : range η ⊆ closure I₀ ∩ closure I₁ :=
      fun x hx => ⟨hc₀ (hE0 hx),hc₁ (hE1 hx)⟩
    apply Subset.antisymm _ hback
    rintro x ⟨hx₀,hx₁⟩
    have hxC₀ : x ∈ range J₀ := by
      rcases (closure_eq_self_union_frontier (s := I₀)).subset hx₀ with hi | hf
      · exact False.elim ((show x ∈ O₁ᶜ from hcli₁ ▸ hx₁) (hi₀O₁ hi))
      · exact hfi₀ ▸ hf
    have hxC₁ : x ∈ range J₁ := by
      rcases (closure_eq_self_union_frontier (s := I₁)).subset hx₁ with hi | hf
      · exact False.elim ((show x ∈ O₀ᶜ from hcli₀ ▸ hx₀) (hi₁O₀ hi))
      · exact hfi₁ ▸ hf
    exact hint.subset ⟨hxC₀,hxC₁⟩
  exact ⟨I₀,I₁,hi₀,hi₁,hic₀,hic₁,hdis,hi₀V,hi₁V,
    hpart,hfi₀,hfi₁,hclunion,hclinter⟩

end RauzyN4.R148PrescribedCrosscutPartition
