import RauzyN4.AnnulusSpliceNormal

/-!
Exact relative-boundary control for the same actual PL surgery map.
The new source chart keeps the two end images and the prescribed late
parametrization; the retained-source map has no other boundary levels.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusPairedCircleSurgery

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open AnnulusSpliceNormal

variable {S E F : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem mem_end_images_iff {B : Set S} {g : S × ℝ → E}
    (hinj : InjOn g (B ×ˢ Icc (0 : ℝ) 1)) {p : S × ℝ}
    (hp : p ∈ B ×ˢ Icc (0 : ℝ) 1) :
    g p ∈ g '' (B ×ˢ {(0 : ℝ)}) ∪ g '' (B ×ˢ {(1 : ℝ)}) ↔ p.2 = 0 ∨ p.2 = 1 := by
  constructor
  · rintro (⟨⟨z, t⟩, ⟨hz, rfl⟩, hzp⟩ | ⟨⟨z, t⟩, ⟨hz, rfl⟩, hzp⟩)
    · have heq := hinj (show (z, (0 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) 1 from ⟨hz, by norm_num⟩) hp hzp
      exact Or.inl (congrArg Prod.snd heq).symm
    · have heq := hinj (show (z, (1 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) 1 from ⟨hz, by norm_num⟩) hp hzp
      exact Or.inr (congrArg Prod.snd heq).symm
  · rintro (hzero | hone)
    · exact Or.inl ⟨p, ⟨hp.1, hzero⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp.1, hone⟩, rfl⟩

theorem relative_boundary_of_end_preserving_chart
    {B : Set S} {A : Set E} {Bd : Set F} {h g : S × ℝ → E} {f : E → F}
    (hh : IsPLHomeomorphOn h (B ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (B ×ˢ Icc (0 : ℝ) 1) A)
    (hg0 : g '' (B ×ˢ {(0 : ℝ)}) = h '' (B ×ˢ {(0 : ℝ)}))
    (hg1 : ∀ z ∈ B, g (z, 1) = h (z, 1))
    (hrelative : ∀ p ∈ B ×ˢ Icc (0 : ℝ) 1, f (h p) ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1) :
    ∀ p ∈ B ×ˢ Icc (0 : ℝ) 1, f (g p) ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hg1image : g '' (B ×ˢ {(1 : ℝ)}) = h '' (B ×ˢ {(1 : ℝ)}) := by
    ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, hzy⟩
      exact ⟨(z, 1), ⟨hz, rfl⟩, (hg1 z hz).symm.trans hzy⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, hzy⟩
      exact ⟨(z, 1), ⟨hz, rfl⟩, (hg1 z hz).trans hzy⟩
  intro p hp
  obtain ⟨q, hq, hqp⟩ := hh.bijOn.surjOn (hg.bijOn.mapsTo hp)
  have hgEnd : g p ∈ h '' (B ×ˢ {(0 : ℝ)}) ∪ h '' (B ×ˢ {(1 : ℝ)}) ↔
      p.2 = 0 ∨ p.2 = 1 := by
    rw [← hg0, ← hg1image]
    exact mem_end_images_iff hg.bijOn.injOn hp
  calc
    f (g p) ∈ Bd ↔ f (h q) ∈ Bd := by rw [hqp]
    _ ↔ q.2 = 0 ∨ q.2 = 1 := hrelative q hq
    _ ↔ h q ∈ h '' (B ×ˢ {(0 : ℝ)}) ∪ h '' (B ×ˢ {(1 : ℝ)}) :=
      (mem_end_images_iff hh.bijOn.injOn hq).symm
    _ ↔ p.2 = 0 ∨ p.2 = 1 := by rw [hqp]; exact hgEnd

theorem retainedInput_boundary_iff {B : Set S} (ψ : S → S) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {p : S × ℝ} (hp : p ∈ B ×ˢ Icc (0 : ℝ) 1) :
    (retainedInput B a b ψ p).2 = 0 ∨ (retainedInput B a b ψ p).2 = 1 ↔
      p.2 = 0 ∨ p.2 = 1 := by
  by_cases ht : p.2 ≤ 1 / 2
  · rw [retainedInput_lower a b ψ hp ht]
    change ((2 * a) * p.2 = 0 ∨ (2 * a) * p.2 = 1) ↔ p.2 = 0 ∨ p.2 = 1
    have hlow : (2 * a) * p.2 ≤ a := by nlinarith
    constructor
    · rintro (hzero | hone)
      · exact Or.inl (by nlinarith)
      · exfalso
        linarith
    · rintro (hzero | hone)
      · exact Or.inl (by rw [hzero]; ring)
      · exfalso
        linarith
  · rw [retainedInput_upper a b ψ (not_le.mp ht)]
    change ((2 * (1 - b)) * p.2 + (2 * b - 1) = 0 ∨
        (2 * (1 - b)) * p.2 + (2 * b - 1) = 1) ↔ p.2 = 0 ∨ p.2 = 1
    have hupp : b < (2 * (1 - b)) * p.2 + (2 * b - 1) := by
      nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 2 * p.2 - 1 by linarith)]
    constructor
    · rintro (hzero | hone)
      · exfalso
        linarith
      · exact Or.inr (by nlinarith)
    · rintro (hzero | hone)
      · exfalso
        linarith
      · exact Or.inr (by rw [hone]; ring)

/-- The actual ambient PL splice has exactly the original target
boundary as its source boundary preimage. -/
theorem paired_splice_relative
    {B : Set S} {A : Set E} {Bd : Set F} {h g : S × ℝ → E} {f : E → F}
    (hh : IsPLHomeomorphOn h (B ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (B ×ˢ Icc (0 : ℝ) 1) A)
    (hg0 : g '' (B ×ˢ {(0 : ℝ)}) = h '' (B ×ˢ {(0 : ℝ)}))
    (hg1 : ∀ z ∈ B, g (z, 1) = h (z, 1))
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hrelative : ∀ p ∈ B ×ˢ Icc (0 : ℝ) 1, f (h p) ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1) :
    ∀ p ∈ B ×ˢ Icc (0 : ℝ) 1,
      AnnulusBandSplicePL.splice B (f ∘ g) a b ψ p ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hgRelative := relative_boundary_of_end_preserving_chart hh hg hg0 hg1 hrelative
  have hmap := retainedInput_mapsTo hψ.bijOn.mapsTo
    (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.le, (hab.trans hb).le⟩)
    (show b ∈ Icc (0 : ℝ) 1 from ⟨(ha.trans hab).le, hb.le⟩)
  intro p hp
  rw [splice_eq_comp_retained]
  exact (hgRelative _ (hmap hp)).trans (retainedInput_boundary_iff ψ ha hab hb hp)

end RauzyN4.AnnulusPairedCircleSurgery
