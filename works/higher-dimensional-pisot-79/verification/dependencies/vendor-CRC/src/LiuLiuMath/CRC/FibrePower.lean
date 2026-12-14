import LiuLiuMath.CRC.Comparison
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Divisibility for a specified finite fibre

The fibre size is computed by Nat.card. The local comparison hypotheses
remain explicit. There is no identification of an arbitrary factor with
the maximal equicontinuous factor here.
-/
set_option autoImplicit false
namespace LiuLiuMath.CRC.Tiles

variable {L T A G Y : Type*} [AddCommGroup L] [AddAction L T]
    [MetricSpace G] [CompactSpace G] [TopologicalSpace Y] [CompactSpace Y]
    [FirstCountableTopology Y] [Finite A] (S : Tiles L T A)

theorem fibre_power (D : Phase G) (g : Y → G) (hg : Continuous g)
    (a : G) [Nonempty {y // g y = a}] [Finite {y // g y = a}]
    (hρ : 1 < S.ρ)
    (rank : ∃ b, Module.finrank ℤ (incidence (blockWord S.σ b)).range ≤ Module.finrank ℤ L)
    (P : Patch L A (Nat.card {y // g y = a})) (r : ℝ)
    (step : S.Compare D g (S.expand P) (S.ρ * r) P r)
    (shifts : ∀ j i, S.Compare D g (S.level j P) (S.height j r)
      (slide (S.ℓ i) (S.level j P)) (S.D.len (S.ℓ i) + S.height j r)) :
    ∃ k : ℕ, Nat.card {y // g y = a} ∣ absNorm S.ρ ^ k := by
  classical
  let c := Nat.card {y // g y = a}
  have hc : 0 < c := Nat.card_pos
  let e := Nat.equivFinOfCardPos hc.ne'
  exact S.eventual_dvd rank P r hc
    (S.common_of_comparison D g hg a e e.injective hc hρ step)
    (fun j i => S.common_of_comparison D g hg a e e.injective hc hρ (shifts j i))

end LiuLiuMath.CRC.Tiles
