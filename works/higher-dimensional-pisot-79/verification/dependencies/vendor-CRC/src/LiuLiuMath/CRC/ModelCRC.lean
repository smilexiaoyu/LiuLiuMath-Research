import LiuLiuMath.CRC.FiniteRank
import LiuLiuMath.CRC.UniformFibres

/-! # Existence and divisibility of the coincidence rank
No hypothesis on the size of any fibre, or on any factor or invariant measure,
is required. A recognisable proper tiling model of the same flow is required. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
namespace RealSubstitution
open Suspension MeasureTheory
variable {A B Y : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nonempty A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Nonempty B]
  [MetricSpace Y] [CompactSpace Y]
  {S : RealSubstitution A} {R : RealSubstitution B} {T : R.Charts Y}
  {u : Flow ℝ S.hull} {v : Flow ℝ Y}

/-- Sufficient geometric data. No arithmetic, degree or rank transfer is assumed. -/
theorem model_crc (hρ : 1 < S.ρ) (prim : Primitive S.σ)
    (pis : S.Conjugates) [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (n : ℕ) (hn : 0 < n) (expansion : R.ρ = S.ρ ^ n)
    (primitive : Primitive R.σ) (proper : ProperEnds R.σ)
    (recoding : S.hull ≃ₜ R.hull) (model : R.hull ≃ₜ Y)
    (conj : ∀ t x, model (recoding (u t x)) = v t (model (recoding x)))
    (metric : T.PatchMetric) (act : T.move = v.toFun)
    (recognize : ∀ m, ∃ p : Y ≃ₜ Y, T.inflate m = p ∧
      ∀ t x, p (v t x) = v (R.ρ^m*t) (p x))
    (minimal : ∀ x, DenseRange (fun t => v t x)) :
    ∃ c : ℕ, HasMaximalRank u c ∧ ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : Nonempty Y := ⟨(T.realizes (Classical.arbitrary B)).choose⟩
  obtain ⟨G,_,_,D,b,g,hmax,rot⟩ := metric_phase v minimal
  obtain ⟨μ,hμ,hreg,inv⟩ := flow_measure v
  have pos := full_support v μ inv minimal
  let M := S.lengthAction (Classical.arbitrary A)
  have hi : IsIntegral ℤ S.ρ := M.expansion_integral
  have he := M.power_field prim hn
  have pR : R.Conjugates := by
    unfold Conjugates
    rw [expansion]
    exact Expansion.conjugates_power hi hn he pis
  have hr : 1 < R.ρ := expansion.symm ▸ one_lt_pow₀ hρ hn.ne'
  have lang := T.model_pairs hr primitive pR act minimal
  have F := hmax.physical metric act rot recognize
    (fun x y h => T.joint μ primitive pR lang act inv minimal ((hmax.kernel x y).mp h))
  obtain ⟨N,hN⟩ := T.fibre_bound hr primitive pR lang metric F.vertex
    (fun n t => (F.moves t).2.comp (F.infl n).2) (by
      intro n t x y h
      rw [F.equiv,F.equiv] at h
      exact (F.respect n x y).mp ((D.iso t).injective h))
  obtain ⟨c,hc⟩ := hmax.bounded_rank (recoding.trans model) (u := u) conj hN
  exact ⟨c,hc,recognizable_crc hρ prim pis dim hc n hn expansion primitive proper
    recoding model conj metric act recognize minimal⟩

end RealSubstitution
end LiuLiuMath.CRC
