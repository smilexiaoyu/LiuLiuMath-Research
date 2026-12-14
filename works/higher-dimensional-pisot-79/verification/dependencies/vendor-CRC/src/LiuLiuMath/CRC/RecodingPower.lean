import LiuLiuMath.CRC.PowerArithmetic
import LiuLiuMath.CRC.MinimumPower
import LiuLiuMath.CRC.CechReindex

/-! # Transport of the power conjecture across a proper return-word model

The physical chart and factor hypotheses apply on the recoded space.
The cohomological assumption, the length field and the divisibility conclusion
refer to the original presentation. The model can use any positive power. -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open IntermediateField Suspension

variable {A B Y G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B] [MetricSpace Y] [CompactSpace Y]
  [MetricSpace G] [CompactSpace G]
  {S : RealSubstitution A} {R : RealSubstitution B} {T : R.Charts Y}
  {D : Phase G} {g : Y → G} {c : ℕ}

omit [MetricSpace Y] [CompactSpace Y] [MetricSpace G] [CompactSpace G] in
theorem pull_minimum {X : Type*} (e : X ≃ Y) (h : Minimum (g ∘ e) c) : Minimum g c := by
  let map (a : G) : {x // (g ∘ e) x = a} ≃ {y // g y = a} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  obtain ⟨low,a,⟨f⟩⟩ := h
  exact ⟨fun z => (low z).map (fun j => j.trans (map z).toEmbedding),
    ⟨a,⟨f.trans (map a)⟩⟩⟩

theorem recoding_power [Nonempty A] (hρ : 1 < S.ρ) (prim : Primitive S.σ)
    (pis : S.Conjugates) [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (n : ℕ) (hn : 0 < n) (expansion : R.ρ = S.ρ ^ n)
    (primitive : Primitive R.σ) (proper : ProperEnds R.σ)
    (recoding : S.hull ≃ₜ R.hull) (model : R.hull ≃ₜ Y)
    (factor : PhysicalFactor T D g)
    (hc : 0 < c) (rank : Minimum (g ∘ (recoding.trans model)) c) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  let a : A := Classical.arbitrary A
  let M := S.lengthAction a
  have hi : IsIntegral ℤ S.ρ := M.expansion_integral
  have he : ℚ⟮S.ρ⟯ = ℚ⟮S.ρ^n⟯ := M.power_field prim hn
  have hd : (minpoly ℤ R.ρ).natDegree = (minpoly ℤ S.ρ).natDegree := by
    rw [expansion,Expansion.degree (hi.pow n),Expansion.degree hi,he]
  have hp : R.Conjugates := by
    unfold Conjugates
    rw [expansion]
    exact Expansion.conjugates_power hi hn he pis
  let e := Cech.reindex recoding
  let : Module.Finite ℚ (Cech.H R.hull) := Module.Finite.equiv e
  have hr : 1 < R.ρ := expansion.symm ▸ one_lt_pow₀ hρ hn.ne'
  have hdim : Module.finrank ℚ (Cech.H R.hull) ≤ (minpoly ℤ R.ρ).natDegree := by
    rw [hd,← e.finrank_eq]
    exact dim
  obtain ⟨k,hk⟩ := minimum_power factor hr primitive hp proper hdim hc
    (pull_minimum (recoding.trans model).toEquiv rank)
  rw [expansion,Expansion.norm_power hi he,← pow_mul] at hk
  exact ⟨_,hk⟩
end LiuLiuMath.CRC.RealSubstitution
