import LiuLiuMath.CRC.ColoursBridge
import LiuLiuMath.CRC.SuspensionCechBridge

/-! # Norm-power divisibility from physical suspension cohomology and local multiplicity -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Suspension
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  (S : RealSubstitution A) {c : ℕ}

def physicalRoof : Roof (Subshift S.σ) where
  height x := S.ℓ (x.val 0)
  cont := (continuous_of_discreteTopology (f := S.ℓ)).comp (coord 0)
  pos x := S.pos (x.val 0)

abbrev hull := MappingTorus S.physicalRoof

theorem cech_local_power (hc : 0 < c) (hρ : 1 < S.ρ)
    (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (large : ¬ IsMeagre (S.geometry.localCount c)) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  let :=  cech_finite S.physicalRoof
  exact S.degree_of_local hc hρ large prim proper ((cech_finrank_le S.physicalRoof).trans dim)

end LiuLiuMath.CRC.RealSubstitution
