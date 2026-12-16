import RauzyN4.R148MarkedCircleArcs

/-! The two actual circle curves obtained by inserting an embedded crosscut.
Their complete union and complete intersection are proved. These are curves,
not yet two disk cells, and no crosscut-separation theorem is assumed. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148CrosscutCirclePair
open R148MarkedCircleArcs R148CyclicLoopCircle
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {X : Type} [MetricSpace X]

theorem crosscut_circle_pair (j : C(loopCircle,X)) (hj : IsClosedEmbedding j)
    (a b : X) (ha : a ∈ range j) (hb : b ∈ range j) (hab : a ≠ b)
    (η : Path a b) (hη : IsClosedEmbedding η)
    (hηC : range η ∩ range j = {a,b}) :
    ∃ (α : Path a b) (β : Path b a) (j₀ j₁ : C(loopCircle,X)),
      IsClosedEmbedding α ∧ IsClosedEmbedding β ∧
      range α ∪ range β = range j ∧ range α ∩ range β = {a,b} ∧
      IsClosedEmbedding j₀ ∧ IsClosedEmbedding j₁ ∧
      range j₀ = range η ∪ range β ∧ range j₁ = range α ∪ range η ∧
      range j₀ ∪ range j₁ = range j ∪ range η ∧
      range j₀ ∩ range j₁ = range η := by
  obtain ⟨α,β,hα,hβ,hcov,habarcs⟩ := exists_marked_arcs j hj a b ha hb hab
  have hαC : range α ⊆ range j := subset_union_left.trans hcov.subset
  have hβC : range β ⊆ range j := subset_union_right.trans hcov.subset
  have hηβ : range η ∩ range β ⊆ {a,b} := by
    rintro z ⟨hzη,hzβ⟩
    exact hηC.subset ⟨hzη,hβC hzβ⟩
  have hαη : range α ∩ range η.symm ⊆ {a,b} := by
    rw [Path.symm_range]
    rintro z ⟨hzα,hzη⟩
    exact hηC.subset ⟨hzη,hαC hzα⟩
  have hηs : Function.Injective η.symm := by
    intro s t he
    apply Subtype.ext
    have h := congrArg Subtype.val (hη.injective he)
    change 1-(s:ℝ) = 1-(t:ℝ) at h
    linarith
  let j₀ := pathToCircle (η.trans β)
  let j₁ := pathToCircle (α.trans η.symm)
  have hj₀ : IsClosedEmbedding j₀ :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap j₀.continuous
      (pathToCircle_trans_injective hη.injective hβ.injective hηβ) j₀.continuous.isClosedMap
  have hj₁ : IsClosedEmbedding j₁ :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap j₁.continuous
      (pathToCircle_trans_injective hα.injective hηs hαη) j₁.continuous.isClosedMap
  have hr₀ : range j₀ = range η ∪ range β := by rw [toCircle_range,Path.trans_range]
  have hr₁ : range j₁ = range α ∪ range η := by rw [toCircle_range,Path.trans_range,Path.symm_range]
  have hends : ({a,b} : Set X) ⊆ range η := by
    rintro z (rfl | rfl)
    · exact ⟨0,η.source⟩
    · exact ⟨1,η.target⟩
  refine ⟨α,β,j₀,j₁,hα,hβ,hcov,habarcs,hj₀,hj₁,hr₀,hr₁,?_,?_⟩
  · rw [hr₀,hr₁,← hcov]
    ext z
    simp only [mem_union]
    tauto
  · rw [hr₀,hr₁]
    ext z
    constructor
    · rintro ⟨hzη | hzβ,hzα | hzη'⟩
      · exact hzη
      · exact hzη
      · exact hends (habarcs.subset ⟨hzα,hzβ⟩)
      · exact hzη'
    · intro hzη
      exact ⟨Or.inl hzη,Or.inr hzη⟩

end RauzyN4.R148CrosscutCirclePair
