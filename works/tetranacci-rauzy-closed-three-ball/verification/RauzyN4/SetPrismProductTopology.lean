import RauzyN4.ActualSurfaceProductTopology

/-!
Literal product and remainder identifications for a polyhedral source
set.  The proper-arc branch uses the standard interval directly,
without a second source triangulation.  All maps below are pointwise
the original PL product and the identity on the actual remainder.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SetPrismProductTopology

open AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {N W : Set E} {A : Set F} {f : F × ℝ → E}
  (hf : IsPLHomeomorphOn f (A ×ˢ Icc (0 : ℝ) 1) W) (hWN : W ⊆ N)

def productWithinHomeomorph : (A × unitInterval) ≃ₜ
    (((↑) : N → E) ⁻¹' W) :=
  (((Homeomorph.Set.prod A (Icc (0 : ℝ) 1)).symm).trans hf.homeomorph).trans
    (ClosedCutCarrierIdentification.subspaceHomeomorph hWN)

theorem productWithinHomeomorph_coe (p : A × unitInterval) :
    (((productWithinHomeomorph hf hWN p : (((↑) : N → E) ⁻¹' W)) : N) : E) =
      f (p.1.val, p.2.val) := rfl

theorem preimage_middleBand {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ((↑) : N → E) ⁻¹' (f '' (A ×ˢ Icc a b)) =
      closedBand (productWithinHomeomorph hf hWN) a b := by
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, hyt⟩
    refine ⟨(⟨y, hy⟩, ⟨t, ha.trans ht.1, ht.2.trans hb⟩), ht, ?_⟩
    exact Subtype.ext hyt
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1.val, p.2.val), ⟨p.1.property, hp⟩, rfl⟩

/-- The same literal complementary carrier equals the relative
closed side used by the actual open-cover comparison. -/
theorem preimage_actual_remainder [CompactSpace A]
    {R : Set E} {a b : ℝ}
    (hR : R = closure (N \ f '' (A ×ˢ Icc a b)))
    {C : Set N} (hC : IsClosed C)
    (hcover : C ∪ ((↑) : N → E) ⁻¹' W = univ)
    (hends : ∀ p : A × unitInterval,
      (productWithinHomeomorph hf hWN p : N) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    ((↑) : N → E) ⁻¹' R = (band (productWithinHomeomorph hf hWN) a b)ᶜ := by
  exact ClosedCutCarrierIdentification.preimage_literal_remainder
    (preimage_middleBand hf hWN ha.le hb.le) hR
    (closed_cut_cover (productWithinHomeomorph hf hWN) a b)
    (closed_cut_regular (productWithinHomeomorph hf hWN) hC hcover hends ha hb hab).1

def actualRemainderHomeomorph [CompactSpace A]
    {R : Set E} {a b : ℝ} (hRN : R ⊆ N)
    (hR : R = closure (N \ f '' (A ×ˢ Icc a b)))
    {C : Set N} (hC : IsClosed C)
    (hcover : C ∪ ((↑) : N → E) ⁻¹' W = univ)
    (hends : ∀ p : A × unitInterval,
      (productWithinHomeomorph hf hWN p : N) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    R ≃ₜ ↥((band (productWithinHomeomorph hf hWN) a b)ᶜ) :=
  (ClosedCutCarrierIdentification.subspaceHomeomorph hRN).trans
    (Homeomorph.setCongr (preimage_actual_remainder hf hWN hR hC hcover hends ha hb hab))

end RauzyN4.SetPrismProductTopology
