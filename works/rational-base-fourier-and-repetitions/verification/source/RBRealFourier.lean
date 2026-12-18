import RBRealFrequency
import RBFourier

open scoped BigOperators

namespace RationalBase

noncomputable def asUnitPhase (u : ℂ) (h : ‖u‖=1) : UnitPhase :=
  ⟨Units.mk0 u (by intro hu; rw [hu,norm_zero] at h; norm_num at h),h⟩

theorem value_asUnitPhase_pow (u : ℂ) (h : ‖u‖=1) (n : Nat) :
    phaseValue (asUnitPhase u h^n)=u^n := by
  change phaseValueHom (asUnitPhase u h^n)=u^n
  rw [map_pow]
  rfl

theorem Base.twistedInteger_realFrequency (b : Base) (u : ℂ) (hu : ‖u‖=1) (θ : ℝ) (n : Nat) :
    b.twistedInteger (asUnitPhase u hu) (realFrequency θ) 0 n =
      u^(b.digitSum n)*Complex.exp (((θ:ℂ)*(n:ℂ))*Complex.I) := by
  unfold Base.twistedInteger
  have merge (v w : UnitPhase) : phaseValue (v*w)=phaseValue v*phaseValue w := rfl
  rw [merge,value_asUnitPhase_pow,pow_zero,one_mul]
  change _*phaseValue (realUnitExp (θ*((n:ℚ):ℝ)))=_
  rw [phaseValue_realUnitExp]
  push_cast
  rfl

/-- The manuscript's nonresonant quantitative bound on ordinary integer
intervals, for every unit complex twist and every real angular frequency. -/
theorem Base.rational_base_real_fourier (b : Base) (hc : Nat.Coprime b.p b.q) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (u : ℂ), ‖u‖=1 → ∀ (θ : ℝ) (X L : Nat), 0<L →
      ‖∑ n ∈ Finset.range L,u^(b.digitSum (X+n))*Complex.exp (((θ:ℂ)*((X+n:Nat):ℂ))*Complex.I)‖
        ≤ C*(L:ℝ)^(1-c*‖1-u^(b.p-b.q)‖^2) := by
  obtain ⟨c,C,hc0,hC0,h⟩ := b.interval_fourier_cancellation hc
  refine ⟨c,C,hc0,hC0,fun u hu θ X L hL => ?_⟩
  have he := h (asUnitPhase u hu) (realFrequency θ) X L hL
  simpa only [finiteIntervalSum,b.twistedInteger_realFrequency,phaseLength,value_asUnitPhase_pow]
    using he

#print axioms Base.rational_base_real_fourier
end RationalBase
