import LiuLiuMath.CRC.TwoSided
import LiuLiuMath.CRC.ProperPower
/-!
# From coinvariants of the two-sided shift to fibre divisibility

The class dimension is taken on the actual substitution language.
The observed tiles, phase factor and local geometric comparisons are inputs.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
variable {L T A G Y : Type*} [AddCommGroup L] [AddAction L T]
    [MetricSpace G] [CompactSpace G] [TopologicalSpace Y] [CompactSpace Y]
    [FirstCountableTopology Y] [Finite A] (S : Tiles L T A)

omit [MetricSpace G] [CompactSpace G] [TopologicalSpace Y] [CompactSpace Y]
    [FirstCountableTopology Y] [Finite A] in
lemma nonempty_block (n : ℕ) (i : A) : blockWord S.σ n i ≠ [] := by
  intro h
  have he : total S.ℓ (blockWord S.σ n i) = itHom S.B n (S.ℓ i) := (S.block n).lengths i
  have hlen := congrArg S.D.len he
  rw [h,total,map_zero,S.length_iter] at hlen
  exact (mul_pos (pow_pos S.positive n) (S.pos i)).ne hlen

/-- Conditional power version with the full rational shift coinvariant space. -/
theorem shift_fibre_power (D : Phase G) (g : Y → G) (hg : Continuous g)
    (a : G) [Nonempty {y // g y = a}] [Finite {y // g y = a}]
    (hρ : 1 < S.ρ) (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (symbolic S.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic S.σ).Coinvariants ≤ Module.finrank ℤ L)
    (P : Patch L A (Nat.card {y // g y = a})) (r : ℝ)
    (step : S.Compare D g (S.expand P) (S.ρ * r) P r)
    (shifts : ∀ j i, S.Compare D g (S.level j P) (S.height j r)
      (slide (S.ℓ i) (S.level j P)) (S.D.len (S.ℓ i) + S.height j r)) :
    ∃ k : ℕ, Nat.card {y // g y = a} ∣ absNorm S.ρ ^ k := by
  have h := symbolic_realizes (interior_of_primitive prim (S.growing hρ)) S.nonempty_block
  exact S.proper_fibre_power D g hg a hρ prim proper
    (((symbolic S.σ).letter_dimension h).trans dim) P r step shifts

end LiuLiuMath.CRC.Tiles
