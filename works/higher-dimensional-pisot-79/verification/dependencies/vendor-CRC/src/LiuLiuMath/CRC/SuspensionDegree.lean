import LiuLiuMath.CRC.SuspensionBridge
import LiuLiuMath.CRC.Degree

/-!
# Applying the degree bound to the geometric tile roof
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
open Suspension
variable {L T A G Y : Type*} [AddCommGroup L] [AddAction L T]
    [TopologicalSpace A] [DiscreteTopology A] (S : Tiles L T A)

/-- The physical length of the letter at coordinate zero. -/
def tileRoof : Roof (Subshift S.σ) where
  height x := S.D.len (S.ℓ (x.val 0))
  cont := (continuous_of_discreteTopology (f := fun i => S.D.len (S.ℓ i))).comp (coord 0)
  pos x := S.pos (x.val 0)

abbrev suspension := MappingTorus S.tileRoof

def unitToReal : MappingTorus (oneRoof (Subshift S.σ)) ≃ₜ S.suspension :=
  roofHomeomorph (symbolic S.σ).shift _ S.tileRoof

variable [Finite A]

theorem suspension_bound [Module.Finite ℚ (H1 S.suspension)]
    (dim : Module.finrank ℚ (H1 S.suspension) ≤ (minpoly ℤ S.ρ).natDegree) :
    Module.Finite ℚ (symbolic S.σ).Coinvariants ∧
    Module.finrank ℚ (symbolic S.σ).Coinvariants ≤ (minpoly ℤ S.ρ).natDegree :=
  ⟨finite_coinvariants S.tileRoof, (finrank_le S.tileRoof).trans dim⟩

variable [MetricSpace G] [CompactSpace G] [TopologicalSpace Y] [CompactSpace Y]
    [FirstCountableTopology Y]

/-- The geometric and phase hypotheses are unchanged from degree_fibre_power. -/
theorem suspension_degree_fibre_power (D : Phase G) (g : Y → G) (hg : Continuous g)
    (a : G) [Nonempty {y // g y = a}] [Finite {y // g y = a}]
    (hρ : 1 < S.ρ) (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (H1 S.suspension)]
    (dim : Module.finrank ℚ (H1 S.suspension) ≤ (minpoly ℤ S.ρ).natDegree)
    (P : Patch L A (Nat.card {y // g y = a})) (r : ℝ)
    (step : S.Compare D g (S.expand P) (S.ρ * r) P r)
    (shifts : ∀ j i, S.Compare D g (S.level j P) (S.height j r)
      (slide (S.ℓ i) (S.level j P)) (S.D.len (S.ℓ i) + S.height j r)) :
    ∃ k : ℕ, Nat.card {y // g y = a} ∣ absNorm S.ρ ^ k := by
  obtain ⟨hf,hd⟩ := S.suspension_bound dim
  exact S.degree_fibre_power D g hg a hρ prim proper hd P r step shifts

end LiuLiuMath.CRC.Tiles
