import LiuLiuMath.CRC.PowerReduction
import LiuLiuMath.CRC.Vertex

/-! # The norm power statement for a recognisable return model
The joint vertex and disjoint tile properties are derived here.
The hypotheses include construction of a proper presentation of the flow. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.RealSubstitution
open Suspension MeasureTheory
variable {A B Y G : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nonempty A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Nonempty B]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MetricSpace G] [CompactSpace G]
  {S : RealSubstitution A} {R : RealSubstitution B} {T : R.Charts Y} {D : Phase G}
  {g : Y → G} {u : Flow ℝ S.hull} {v : Flow ℝ Y} {b : Flow ℝ G} {c : ℕ}

/-- Sufficient geometric data. No arithmetic, degree or rank transfer is assumed. -/
theorem geometric_crc (hρ : 1 < S.ρ) (prim : Primitive S.σ)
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
    (lang : T.LegalPairs) (μ : Measure Y) [IsFiniteMeasure μ] [Measure.Regular μ]
    [μ.IsOpenPosMeasure] (inv : ∀ t, MeasurePreserving (v t) μ μ)
    (minimal : ∀ x, DenseRange (fun t => v t x)) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  let M := S.lengthAction (Classical.arbitrary A)
  have hi : IsIntegral ℤ S.ρ := M.expansion_integral
  have he := M.power_field prim hn
  have pR : R.Conjugates := by
    unfold Conjugates
    rw [expansion]
    exact Expansion.conjugates_power hi hn he pis
  exact power_reduction hρ prim pis dim hc rank n hn expansion primitive proper
    recoding model conj hmax metric act rot recognize
    (fun x y h => T.joint μ primitive pR lang act inv minimal ((hmax.kernel x y).mp h))

end LiuLiuMath.CRC.RealSubstitution
