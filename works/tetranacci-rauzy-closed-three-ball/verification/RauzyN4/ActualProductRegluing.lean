import RauzyN4.PinnedLoopCompatible

/-!
Reassemble products on the actual complementary pieces of one cut.
The overlap is the specified whole product wall; both original piece
maps, the lower identity, the upper face and the old wall are retained.
This is the regluing step used after a smaller actual cut is solved.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualProductRegluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Gluing two already constructed smaller products preserves their
entire maps.  All input sets are the literal pieces of the original
carrier, including the whole overlap and the original wall. -/
theorem exists_actual_reglued_product
    {A S T N R W B B₀ B₁ Z : Set E} {f g w : E × ℝ → E}
    (hS : IsPolyhedron S) (hT : IsPolyhedron T)
    (hsource : S ∪ T = A) (htarget : R ∪ W = N) (htop : B₀ ∪ B₁ = B)
    (hf : IsPLHomeomorphOn f (S ×ˢ Icc (0 : ℝ) 1) R)
    (hg : IsPLHomeomorphOn g (T ×ˢ Icc (0 : ℝ) 1) W)
    (hagrees : EqOn f g ((S ∩ T) ×ˢ Icc (0 : ℝ) 1))
    (hmeet : R ∩ W = f '' ((S ∩ T) ×ˢ Icc (0 : ℝ) 1))
    (hf₀ : ∀ x ∈ S, f (x, 0) = x) (hg₀ : ∀ x ∈ T, g (x, 0) = x)
    (hf₁ : f '' (S ×ˢ ({1} : Set ℝ)) = B₀)
    (hg₁ : g '' (T ×ˢ ({1} : Set ℝ)) = B₁)
    (hZA : Z ⊆ A)
    (hfw : EqOn f w ((S ∩ Z) ×ˢ Icc (0 : ℝ) 1))
    (hgw : EqOn g w ((T ∩ Z) ×ˢ Icc (0 : ℝ) 1)) :
    ∃ H : E × ℝ → E,
      IsPLHomeomorphOn H (A ×ˢ Icc (0 : ℝ) 1) N ∧
      EqOn H f (S ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn H g (T ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, H (x, 0) = x) ∧
      H '' (A ×ˢ ({1} : Set ℝ)) = B ∧
      EqOn H w (Z ×ˢ Icc (0 : ℝ) 1) := by
  have hinter : (S ×ˢ Icc (0 : ℝ) 1) ∩ (T ×ˢ Icc (0 : ℝ) 1) =
      (S ∩ T) ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    simp only [mem_inter_iff, mem_prod]
    tauto
  have hsurj : SurjOn f
      ((S ×ˢ Icc (0 : ℝ) 1) ∩ (T ×ˢ Icc (0 : ℝ) 1)) (R ∩ W) := by
    rw [hinter, hmeet]
    exact surjOn_image f ((S ∩ T) ×ˢ Icc (0 : ℝ) 1)
  obtain ⟨H, hH, hHf, hHg⟩ := exists_isPLHomeomorphOn_union
    (hS.prod isHPolytope_Icc.isPolyhedron) (hT.prod isHPolytope_Icc.isPolyhedron)
    hf hg (by rwa [hinter]) hsurj
  have hH' : IsPLHomeomorphOn H (A ×ˢ Icc (0 : ℝ) 1) N := by
    rwa [← union_prod, hsource, htarget] at hH
  refine ⟨H, hH', hHf, hHg, ?_, ?_, ?_⟩
  · intro x hx
    rcases hsource.symm.subset hx with hx | hx
    · exact (hHf ⟨hx, le_rfl, zero_le_one⟩).trans (hf₀ x hx)
    · exact (hHg ⟨hx, le_rfl, zero_le_one⟩).trans (hg₀ x hx)
  · apply Subset.antisymm
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = 1 := ht
      subst t
      rcases hsource.symm.subset hx with hx | hx
      · apply htop.subset
        left
        rw [← hf₁, hHf ⟨hx, zero_le_one, le_rfl⟩]
        exact ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩
      · apply htop.subset
        right
        rw [← hg₁, hHg ⟨hx, zero_le_one, le_rfl⟩]
        exact ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩
    · intro y hy
      rcases htop.symm.subset hy with hy | hy
      · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩ := hf₁.symm.subset hy
        have ht' : t = 1 := ht
        subst t
        exact ⟨(x, 1), ⟨hsource.subset (Or.inl hx), rfl⟩,
          (hHf ⟨hx, zero_le_one, le_rfl⟩).trans hxy⟩
      · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩ := hg₁.symm.subset hy
        have ht' : t = 1 := ht
        subst t
        exact ⟨(x, 1), ⟨hsource.subset (Or.inr hx), rfl⟩,
          (hHg ⟨hx, zero_le_one, le_rfl⟩).trans hxy⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases hsource.symm.subset (hZA hx) with hxS | hxT
    · exact (hHf ⟨hxS, ht⟩).trans (hfw ⟨⟨hxS, hx⟩, ht⟩)
    · exact (hHg ⟨hxT, ht⟩).trans (hgw ⟨⟨hxT, hx⟩, ht⟩)

end RauzyN4.ActualProductRegluing
