import LiuLiuMath.CRC.ColoursMinimum

/-!
# Entry points using the fixed-time neighbourhood relation

The only count below refers to equivalence classes of actual placed
letters covering a time. Invariance, choice of labels, uniform
separation on an interval, and common cuts are all conclusions.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC
open Filter
namespace Geometry
variable {L A : Type*} [AddCommGroup L] (G : Geometry L A) {c : ℕ}

def localCount (c : ℕ) : Set ℝ :=
  {t | ∃ hr : G.Regular t, Nat.card (Quotient (localSetoid hr)) = c}

theorem residual_of_local [Finite A] (hc : 0 < c) (hρ : 1 < G.ρ)
    (large : ¬ IsMeagre (G.localCount c)) :
    ∀ᶠ t in residual ℝ, Nat.card (G.Fibre t) = c := by
  apply residual_of_nonmeagre_count hc hρ
  intro hm
  apply large (hm.mono ?_)
  rintro t ⟨hr,he⟩
  exact (local_card hr).symm.trans he

/-- The resulting Tiles object uses the actual quotient and has a complete
packet with exact common cuts for the step and every generator at every level. -/
theorem build [Finite A] (hc : 0 < c) (hρ : 1 < G.ρ)
    (large : ¬ IsMeagre (G.localCount c)) :
    ∃ H : G.Generic c, H.good ∈ residual ℝ ∧ H.good ⊆ G.localCount c ∧
      (∃ (P : Patch L A c) (r b : ℝ), r < b ∧ H.tiles.FullTo P r b) ∧
      ∃ Q : Patch L A c,
        H.tiles.Common (H.tiles.expand Q) (H.tiles.ρ * 0) Q 0 ∧
        ∀ j i, H.tiles.Common (H.tiles.level j Q) (H.tiles.height j 0)
          (slide (H.tiles.ℓ i) (H.tiles.level j Q)) (H.tiles.D.len (H.tiles.ℓ i) +
            H.tiles.height j 0) := by
  obtain ⟨H,hH,reg⟩ := G.generic_of_residual hc (G.residual_of_local hc hρ large)
  obtain ⟨P,r,b,hr,h⟩ := H.interval_of_nonmeagre (not_isMeagre_of_mem_residual hH)
  exact ⟨H,hH,fun t ht => ⟨reg t ht,(local_card (reg t ht)).trans (H.count t ht)⟩,
    ⟨P,r,b,hr,h.full hr.le le_rfl⟩,H.comparisons hρ hr h⟩

end Geometry

namespace RealSubstitution
variable {A : Type*} (S : RealSubstitution A) {c : ℕ}

/-- A norm-power theorem for the local class count. Identifying that
count with the MEF coincidence rank is a separate dynamical problem. -/
theorem degree_of_local [Finite A] (hc : 0 < c) (hρ : 1 < S.ρ)
    (large : ¬ IsMeagre (S.geometry.localCount c))
    (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (symbolic S.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic S.σ).Coinvariants ≤ (minpoly ℤ S.ρ).natDegree) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k :=
  S.degree_of_residual hc (S.geometry.residual_of_local hc hρ large) hρ prim proper dim

end RealSubstitution
end LiuLiuMath.CRC
