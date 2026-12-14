import LiuLiuMath.CRC.RecodingPower
import LiuLiuMath.CRC.RankTransport

/-! # The power formulation reduced to construction of a proper dynamical model
The coincidence rank and cohomology below refer to the original flow.
The recoded model has no assumption about fibre sizes or persistent widths. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.RealSubstitution
open Suspension
variable {A B Y G : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nonempty A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B]
  [MetricSpace Y] [CompactSpace Y] [MetricSpace G] [CompactSpace G]
  {S : RealSubstitution A} {R : RealSubstitution B} {T : R.Charts Y} {D : Phase G}
  {g : Y → G} {u : Flow ℝ S.hull} {v : Flow ℝ Y} {b : Flow ℝ G} {c : ℕ}

/-- Sufficient geometric data. No arithmetic, degree or rank transfer is assumed. -/
theorem power_reduction (hρ : 1 < S.ρ) (prim : Primitive S.σ)
    (pis : S.Conjugates) [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (hc : 0 < c) (rank : HasMaximalRank u c)
    (n : ℕ) (hn : 0 < n) (expansion : R.ρ = S.ρ ^ n)
    (primitive : Primitive R.σ) (proper : ProperEnds R.σ)
    (recoding : S.hull ≃ₜ R.hull) (model : R.hull ≃ₜ Y)
    (conj : ∀ t x, model (recoding (u t x)) = v t (model (recoding x)))
    (hmax : IsMaximalEquicontinuous v b g)
    (metric : T.PatchMetric) (act : T.move = v.toFun) (rot : D.move = b.toFun)
    (recognize : ∀ m, ∃ p : Y ≃ₜ Y, T.inflate m = p ∧
      ∀ t x, p (v t x) = v (R.ρ^m*t) (p x))
    (vertex : ∀ x y, g x = g y → T.JointVertex x y) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k :=
  recoding_power hρ prim pis dim n hn expansion primitive proper recoding model
    (hmax.physical metric act rot recognize vertex) hc
    (rank.transport hmax (recoding.trans model) conj)

end LiuLiuMath.CRC.RealSubstitution
