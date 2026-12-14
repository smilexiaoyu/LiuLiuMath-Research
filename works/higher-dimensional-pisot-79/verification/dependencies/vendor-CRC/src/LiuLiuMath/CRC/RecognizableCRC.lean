import LiuLiuMath.CRC.ModelPairs

/-! # The norm power theorem from a recognisable proper model of the original flow -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
namespace RealSubstitution
open Suspension MeasureTheory
variable {A B Y : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nonempty A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Nonempty B]
  [MetricSpace Y] [CompactSpace Y]
  {S : RealSubstitution A} {R : RealSubstitution B} {T : R.Charts Y}
  {u : Flow ℝ S.hull} {v : Flow ℝ Y} {c : ℕ}

/-- Sufficient geometric data. No arithmetic, degree or rank transfer is assumed. -/
theorem recognizable_crc (hρ : 1 < S.ρ) (prim : Primitive S.σ)
    (pis : S.Conjugates) [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (rank : HasMaximalRank u c)
    (n : ℕ) (hn : 0 < n) (expansion : R.ρ = S.ρ ^ n)
    (primitive : Primitive R.σ) (proper : ProperEnds R.σ)
    (recoding : S.hull ≃ₜ R.hull) (model : R.hull ≃ₜ Y)
    (conj : ∀ t x, model (recoding (u t x)) = v t (model (recoding x)))
    (metric : T.PatchMetric) (act : T.move = v.toFun)
    (recognize : ∀ m, ∃ p : Y ≃ₜ Y, T.inflate m = p ∧
      ∀ t x, p (v t x) = v (R.ρ^m*t) (p x))
    (minimal : ∀ x, DenseRange (fun t => v t x)) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  have hc : 0 < c := by
    obtain ⟨Z,_,_,_,d,p,hp,⟨z,hz⟩,_⟩ := rank
    obtain ⟨x,hx⟩ := hp.1.surj z
    have : Nonempty {x // p x = z} := ⟨⟨x,hx⟩⟩
    have h : 0 < ENat.card {x // p x = z} := ENat.card_pos
    change ENat.card {x // p x = z} = (c:ℕ∞) at hz
    rw [hz] at h
    exact_mod_cast h
  let M := S.lengthAction (Classical.arbitrary A)
  have hi : IsIntegral ℤ S.ρ := M.expansion_integral
  have he := M.power_field prim hn
  have pR : R.Conjugates := by
    unfold Conjugates
    rw [expansion]
    exact Expansion.conjugates_power hi hn he pis
  have hr : 1 < R.ρ := expansion.symm ▸ one_lt_pow₀ hρ hn.ne'
  exact proper_model_crc hρ prim pis dim hc rank n hn expansion primitive proper recoding model
    conj metric act recognize (T.model_pairs hr primitive pR act minimal) minimal

end RealSubstitution
end LiuLiuMath.CRC
