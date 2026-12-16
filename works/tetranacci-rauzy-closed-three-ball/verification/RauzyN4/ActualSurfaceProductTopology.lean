import RauzyN4.ActualSurfaceProductCut
import RauzyN4.AnnularPrismClosedCut
import RauzyN4.ClosedCutCarrierIdentification

/-! The finite PL middle cut and the topological product cut are the
same subsets of the same original manifold.  Their comparison maps
are pointwise identities. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualSurfaceProductTopology

open AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  (N : Geometry.SimplicialComplex ℝ E) (A : Geometry.SimplicialComplex ℝ F)
  {f : F × ℝ → E} {W : Set E}
  (hf : IsPLHomeomorphOn f (A.space ×ˢ Icc (0 : ℝ) 1) W)
  (hWN : W ⊆ N.space)

def productWithinHomeomorph : (A.space × unitInterval) ≃ₜ
    (((↑) : N.space → E) ⁻¹' W) :=
  (((Homeomorph.Set.prod A.space (Icc (0 : ℝ) 1)).symm).trans hf.homeomorph).trans
    (ClosedCutCarrierIdentification.subspaceHomeomorph hWN)

theorem productWithinHomeomorph_coe (p : A.space × unitInterval) :
    (((productWithinHomeomorph N A hf hWN p :
      (((↑) : N.space → E) ⁻¹' W)) : N.space) : E) = f (p.1.val, p.2.val) := rfl

theorem preimage_middleBand {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ((↑) : N.space → E) ⁻¹' (f '' (A.space ×ˢ Icc a b)) =
      closedBand (productWithinHomeomorph N A hf hWN) a b := by
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, hyt⟩
    refine ⟨(⟨y, hy⟩, ⟨t, ha.trans ht.1, ht.2.trans hb⟩), ht, ?_⟩
    exact Subtype.ext hyt
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1.val, p.2.val), ⟨p.1.property, hp⟩, rfl⟩

theorem preimage_productLevel {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((↑) : N.space → E) ⁻¹' (f '' (A.space ×ˢ {s})) =
      level (productWithinHomeomorph N A hf hWN) s := by
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, hyt⟩
    have ht' : t = s := ht
    subst t
    exact ⟨(⟨y, hy⟩, ⟨s, hs⟩), rfl, Subtype.ext hyt⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1.val, p.2.val), ⟨p.1.property, hp⟩, rfl⟩

/-- The finite remainder manufactured by the PL cut is exactly the
closed side whose open enlargement enters the HNN comparison. -/
theorem preimage_actual_remainder [Finite A.faces]
    {a b : ℝ} (T : ActualSurfaceProductCut.Data N A f a b)
    {C : Set N.space} (hC : IsClosed C)
    (hcover : C ∪ ((↑) : N.space → E) ⁻¹' W = univ)
    (hends : ∀ p : A.space × unitInterval,
      (productWithinHomeomorph N A hf hWN p : N.space) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    ((↑) : N.space → E) ⁻¹' T.remainder.space =
      (band (productWithinHomeomorph N A hf hWN) a b)ᶜ := by
  letI : CompactSpace A.space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space A).isCompact
  have hQ : ((↑) : N.space → E) ⁻¹' T.neighborhood.space =
      closedBand (productWithinHomeomorph N A hf hWN) a b := by
    rw [T.neighborhood_space]
    exact preimage_middleBand N A hf hWN ha.le hb.le
  exact ClosedCutCarrierIdentification.preimage_literal_remainder hQ T.remainder_space
    (closed_cut_cover (productWithinHomeomorph N A hf hWN) a b)
    (closed_cut_regular (productWithinHomeomorph N A hf hWN)
      hC hcover hends ha hb hab).1

/-- A pointwise identity between the actual finite remainder carrier
and the topological cut side; in particular it retains all old walls. -/
def actualRemainderHomeomorph [Finite A.faces]
    {a b : ℝ} (T : ActualSurfaceProductCut.Data N A f a b)
    {C : Set N.space} (hC : IsClosed C)
    (hcover : C ∪ ((↑) : N.space → E) ⁻¹' W = univ)
    (hends : ∀ p : A.space × unitInterval,
      (productWithinHomeomorph N A hf hWN p : N.space) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    T.remainder.space ≃ₜ ↥((band (productWithinHomeomorph N A hf hWN) a b)ᶜ) :=
  (ClosedCutCarrierIdentification.subspaceHomeomorph T.remainder_subset).trans
    (Homeomorph.setCongr (preimage_actual_remainder N A hf hWN T hC hcover hends ha hb hab))

end RauzyN4.ActualSurfaceProductTopology
