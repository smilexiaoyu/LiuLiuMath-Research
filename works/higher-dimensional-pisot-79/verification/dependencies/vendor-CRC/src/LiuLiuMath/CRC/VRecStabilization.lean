import LiuLiuMath.CRC.VRecOffsets

/-! # Simultaneous stabilization of the offset sets -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Filter Set
variable {A Y : Type} {S : RealSubstitution A}

/-- In a bounded interval, a positive gap makes a set finite. -/
lemma vrec_finite_of_gap {F : Set ℝ} {L δ : ℝ} (bounded : F ⊆ Icc 0 L) (hδ : 0 < δ)
    (gap : ∀ r s, r ∈ F → s ∈ F → r < s → δ ≤ s - r) : F.Finite := by
  have tb : TotallyBounded F := TotallyBounded.subset bounded isCompact_Icc.totallyBounded
  obtain ⟨t, ht, ft, cov⟩ := Metric.finite_approx_of_totallyBounded tb δ hδ
  apply ft.subset
  intro r hr
  obtain ⟨s, hs, hd⟩ := mem_iUnion₂.mp (cov hr)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hd
  rcases lt_trichotomy r s with h | h | h
  · linarith [gap r s hr (ht hs) h]
  · exact h.symm ▸ hs
  · linarith [gap s r (ht hs) hr h]

lemma vrec_eventually_eq {f : ℕ → Set A} (mono : Monotone f) (fin : (⋃ n, f n).Finite) :
    ∀ᶠ n in atTop, f n = ⋃ m, f m := by
  have h : ∀ᶠ n in atTop, ∀ r ∈ ⋃ m, f m, r ∈ f n := by
    apply fin.eventually_all.mpr
    intro r hr
    obtain ⟨m, hm⟩ := mem_iUnion.mp hr
    filter_upwards [eventually_ge_atTop m] with n hn
    exact mono hn hm
  filter_upwards [h] with n hn
  exact Subset.antisymm (subset_iUnion f n) (fun r hr => hn r hr)

namespace Charts
variable [MetricSpace Y] (T : S.Charts Y)

/-- Stabilization is simultaneous over all triples of letters, including triples
whose last two entries never occur consecutively. -/
theorem vrec_stabilization [Finite A] (hρ : 1 < S.ρ) (proper : ProperEnds S.σ)
    (positive : ∀ a b, b ∈ S.σ a) (onto : ∀ n, Function.Surjective (T.inflate n))
    (seq : ∀ n x, T.inflate (n + 1) x = T.inflate 1 (T.inflate n x))
    (covers : ∀ x t, ∃ u a, T.occ x u a ∧ u ≤ t ∧ t < u + S.ℓ a)
    (aper : ∀ p : ℝ, 0 < p → ¬ (∀ x u a, T.occ x u a → T.occ x (u+p) a))
    {j : ℕ} (large : ∀ a c, S.ℓ a < S.ρ ^ j * S.ℓ c) :
    ∀ᶠ n : ℕ in atTop, ∀ a b c, T.vrecOffsets j n a b c = ⋃ m, T.vrecOffsets j m a b c := by
  obtain ⟨δ, hδ, gap⟩ := T.vrec_offset_separation hρ proper positive onto seq covers aper large
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
  apply vrec_eventually_eq (T.vrec_mono seq j a b c)
  apply vrec_finite_of_gap (L := S.ρ ^ j * S.ℓ b) _ hδ (gap a b c)
  apply iUnion_subset
  intro n r hr
  exact ⟨hr.1, hr.2.1⟩

end Charts
end LiuLiuMath.CRC.RealSubstitution
