import RauzyN4.R148MarkedBinarySplit

/-! Alternating marked pairs on a genuine circle, proved solely using
connected images and the exact full intersection of the two circle arcs.
No ambient planar chart or planar Jordan theorem is used. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148CircleAlternatingPairs
open R148FiniteJordanProtection R148MarkedCircleArcs
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {X : Type} [MetricSpace X]

/-- A path along C between opposite open arcs must hit one of their cut points. -/
theorem path_hits_cut_pair (C : Set X) {x y a b : X}
    (α : Path x y) (β : Path y x) (hcov : range α ∪ range β = C)
    (hmeet : range α ∩ range β = {x,y}) (ha : a ∉ range β) (hb : b ∉ range α)
    (γ : Path a b) (hγC : range γ ⊆ C) : x ∈ range γ ∨ y ∈ range γ := by
  by_contra hn
  have hx : x ∉ range γ := fun h => hn (Or.inl h)
  have hy : y ∉ range γ := fun h => hn (Or.inr h)
  have hcover : range γ ⊆ (range β)ᶜ ∪ (range α)ᶜ := by
    intro z hz
    by_cases hzb : z ∈ range β
    · exact Or.inr (fun hza => (hmeet.subset ⟨hza,hzb⟩).elim
        (fun he => hx (he ▸ hz)) (fun he => hy (he ▸ hz)))
    · exact Or.inl hzb
  obtain ⟨z,hz,hzb,hza⟩ := (isPreconnected_range γ.continuous)
    _ _ (isCompact_range β.continuous).isClosed.isOpen_compl
    (isCompact_range α.continuous).isClosed.isOpen_compl hcover
    ⟨a,⟨0,γ.source⟩,ha⟩ ⟨b,⟨1,γ.target⟩,hb⟩
  exact (hcov.symm.subset (hγC hz)).elim hza hzb

/-- Reversing the roles of the two marked pairs preserves separation.
The conclusion includes EXCLUSION from the other closed arc. -/
theorem alternating_pairs (C : Set X) {x y a b : X}
    (α : Path x y) (β : Path y x) (hcov : range α ∪ range β = C)
    (hmeet : range α ∩ range β = {x,y}) (ha : a ∉ range β) (hb : b ∉ range α)
    (σ : Path a b) (τ : Path b a) (hst : range σ ∪ range τ = C)
    (hint : range σ ∩ range τ = {a,b}) :
    (x ∈ range σ ∧ x ∉ range τ ∧ y ∈ range τ ∧ y ∉ range σ) ∨
    (x ∈ range τ ∧ x ∉ range σ ∧ y ∈ range σ ∧ y ∉ range τ) := by
  have hxα : x ∈ range α := ⟨0,α.source⟩
  have hxβ : x ∈ range β := ⟨1,β.target⟩
  have hyα : y ∈ range α := ⟨1,α.target⟩
  have hyβ : y ∈ range β := ⟨0,β.source⟩
  have hxne : x ≠ a ∧ x ≠ b := ⟨fun h => ha (h ▸ hxβ),fun h => hb (h ▸ hxα)⟩
  have hyne : y ≠ a ∧ y ≠ b := ⟨fun h => ha (h ▸ hyβ),fun h => hb (h ▸ hyα)⟩
  have hxnot : ¬ (x ∈ range σ ∧ x ∈ range τ) :=
    fun h => (hint.subset h).elim hxne.1 hxne.2
  have hynot : ¬ (y ∈ range σ ∧ y ∈ range τ) :=
    fun h => (hint.subset h).elim hyne.1 hyne.2
  have hσ := path_hits_cut_pair C α β hcov hmeet ha hb σ
    (subset_union_left.trans hst.subset)
  have hτ := path_hits_cut_pair C α β hcov hmeet ha hb τ.symm
    (by rw [Path.symm_range]; exact subset_union_right.trans hst.subset)
  rw [Path.symm_range] at hτ
  tauto

/-- Each open circle arc has a literal point different from both endpoints. -/
theorem midpoint_not_endpoints {x y : X} (α : Path x y) (hα : IsClosedEmbedding α) :
    ∃ z ∈ range α, z ≠ x ∧ z ≠ y := by
  let t : unitInterval := ⟨1/2,by norm_num⟩
  refine ⟨α t,mem_range_self t,?_,?_⟩
  · intro h
    have he := congrArg Subtype.val (hα.injective (h.trans α.source.symm))
    norm_num [t] at he
  · intro h
    have he := congrArg Subtype.val (hα.injective (h.trans α.target.symm))
    norm_num [t] at he

/-- Disjoint ambient endpoint patches force the opposite-circle-arc condition. -/
theorem alternating_endpoint_patches (C : Set X) {x y : X}
    (α : Path x y) (β : Path y x) (hα : IsClosedEmbedding α) (hβ : IsClosedEmbedding β)
    (hcov : range α ∪ range β = C) (hmeet : range α ∩ range β = {x,y}) :
    ∃ N M : Set X, IsOpen N ∧ IsOpen M ∧ Disjoint N M ∧
      (C ∩ N).Nonempty ∧ (C ∩ M).Nonempty ∧
      N ⊆ (range β)ᶜ ∧ M ⊆ (range α)ᶜ := by
  obtain ⟨u,hu,hux,huy⟩ := midpoint_not_endpoints α hα
  obtain ⟨v,hv,hvy,hvx⟩ := midpoint_not_endpoints β hβ
  have huβ : u ∉ range β := fun h => (hmeet.subset ⟨hu,h⟩).elim hux huy
  have hvα : v ∉ range α := fun h => (hmeet.subset ⟨h,hv⟩).elim hvx hvy
  have huv : u ≠ v := fun h => huβ (h.symm ▸ hv)
  obtain ⟨N,M,hN,hM,huN,hvM,hd⟩ := t2_separation huv
  refine ⟨N ∩ (range β)ᶜ,M ∩ (range α)ᶜ,
    hN.inter (isCompact_range β.continuous).isClosed.isOpen_compl,
    hM.inter (isCompact_range α.continuous).isClosed.isOpen_compl,
    hd.mono inter_subset_left inter_subset_left,
    ⟨u,hcov.subset (Or.inl hu),huN,huβ⟩,
    ⟨v,hcov.subset (Or.inr hv),hvM,hvα⟩,inter_subset_right,inter_subset_right⟩

end RauzyN4.R148CircleAlternatingPairs
