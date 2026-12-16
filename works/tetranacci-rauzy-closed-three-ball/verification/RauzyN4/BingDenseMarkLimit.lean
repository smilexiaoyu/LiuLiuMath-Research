import Mathlib

/-! Recover the target in a uniform limit from recurrent hits on dense marks. -/

open Set Filter Metric
open scoped Topology

namespace RauzyN4.BingDenseMarkLimit

/-- Marks may be hit by different source points and at different subsequences
of times. Compactness makes the limiting image closed. -/
theorem subset_image_of_dense_marks {X : Type*} [MetricSpace X] {A B G : Set X}
    (h : X ≃ₜ X) (H : ℕ → X → X) (hA : IsCompact A)
    (hlim : TendstoUniformly H h atTop) (hBG : B ⊆ closure G)
    (hhits : ∀ p ∈ G, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∃ x ∈ A, dist (H n x) p < ε) :
    B ⊆ h '' A := by
  have hclosed : IsClosed (h '' A) := (hA.image h.continuous).isClosed
  refine hBG.trans (closure_minimal ?_ hclosed)
  intro p hp
  apply hclosed.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hsmall := Metric.tendstoUniformly_iff.mp hlim (ε / 2) (half_pos hε)
  obtain ⟨n, ⟨x, hx, hxp⟩, hn⟩ :=
    ((hhits p hp (ε / 2) (half_pos hε)).and_eventually hsmall).exists
  refine ⟨h x, mem_image_of_mem h hx, ?_⟩
  calc
    dist p (h x) ≤ dist p (H n x) + dist (H n x) (h x) := dist_triangle _ _ _
    _ < ε := by
      rw [dist_comm p (H n x), dist_comm (H n x) (h x)]
      linarith [hn x]

/-- For a dense set of marks contained in the target, recurrent hits are also
necessary: the preimage of each mark in the limiting image works eventually. -/
theorem subset_image_iff_frequent_hits {X : Type*} [MetricSpace X] {A B G : Set X}
    (h : X ≃ₜ X) (H : ℕ → X → X) (hA : IsCompact A)
    (hlim : TendstoUniformly H h atTop) (hGB : G ⊆ B) (hBG : B ⊆ closure G) :
    B ⊆ h '' A ↔ ∀ p ∈ G, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∃ x ∈ A, dist (H n x) p < ε := by
  constructor
  · intro hBA p hp ε hε
    obtain ⟨x, hx, rfl⟩ := hBA (hGB hp)
    apply (Metric.tendstoUniformly_iff.mp hlim ε hε).frequently.mono
    intro n hn
    refine ⟨x, hx, ?_⟩
    rw [dist_comm (H n x) (h x)]
    exact hn x
  · exact subset_image_of_dense_marks h H hA hlim hBG

/-- Each stage has a finite net for the entire target. The mesh of the net and
the errors when realizing its marks in the same stage image can decay separately. -/
theorem subset_image_of_finite_nets {X : Type*} [MetricSpace X] {A B : Set X}
    (h : X ≃ₜ X) (H : ℕ → X → X) (hA : IsCompact A) (hlim : TendstoUniformly H h atTop)
    (marks : ℕ → Finset X) (mesh err : ℕ → ℝ)
    (hmesh : Tendsto mesh atTop (𝓝 0)) (herr : Tendsto err atTop (𝓝 0))
    (hcover : ∀ n p, p ∈ B → ∃ z ∈ marks n, dist p z ≤ mesh n)
    (hrealize : ∀ n z, z ∈ marks n → ∃ x ∈ A, dist (H n x) z ≤ err n) :
    B ⊆ h '' A := by
  apply subset_image_of_dense_marks (G := B) h H hA hlim subset_closure
  intro p hp ε hε
  have hsmall := (hmesh.eventually_lt_const (half_pos hε)).and
    (herr.eventually_lt_const (half_pos hε))
  apply hsmall.frequently.mono
  intro n hn
  obtain ⟨z, hz, hpz⟩ := hcover n p hp
  obtain ⟨x, hx, hxz⟩ := hrealize n z hz
  refine ⟨x, hx, ?_⟩
  calc
    dist (H n x) p ≤ dist (H n x) z + dist z p := dist_triangle _ _ _
    _ < ε := by rw [dist_comm z p]; linarith [hn.1, hn.2]

end RauzyN4.BingDenseMarkLimit
