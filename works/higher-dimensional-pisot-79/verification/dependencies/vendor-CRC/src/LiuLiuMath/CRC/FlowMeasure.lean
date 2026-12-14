import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Dynamics.Flow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Invariant measures on compact flows
Take a cluster point of measures invariant under successively finer
factorial time steps. The rational-time identities extend by continuity. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open MeasureTheory Filter Topology Set
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (A : Flow ℝ X)

lemma time_mul {μ : Measure X} {t : ℝ} (h : MeasurePreserving (A t) μ μ) (z : ℤ) :
    MeasurePreserving (A (z*t)) μ μ := by
  have hn (n : ℕ) : MeasurePreserving (A (n*t)) μ μ := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul,show A 0 = id from funext A.map_zero_apply]
      exact MeasurePreserving.id μ
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,show A (n*t+t) = A (n*t) ∘ A t from
        funext (A.map_add _ _)]
      exact ih.comp h
  cases z with
  | ofNat n => simpa using hn n
  | negSucc n =>
    let s : ℝ := ((n+1:ℕ):ℝ)*t
    have he : A (-s) ∘ A s = id := by
      ext x
      simp only [Function.comp_apply,← A.map_add,neg_add_cancel,A.map_zero_apply,id_eq]
    have hm := (A.continuous_toFun (-s)).measurable
    have hp : μ.map (A s) = μ := (hn (n+1)).map_eq
    have ho := Measure.map_map hm (A.continuous_toFun s).measurable (μ := μ)
    rw [hp,he,Measure.map_id] at ho
    have e : ((Int.negSucc n : ℤ) : ℝ)*t = -s := by simp [s]; ring
    rw [e]
    exact ⟨hm,ho⟩

variable [T2Space X] [CompactSpace X] [Nonempty X]
theorem flow_measure :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Measure.Regular μ ∧
      ∀ t, MeasurePreserving (A t) μ μ := by
  have each (n : ℕ) : ∃ μ : ProbabilityMeasure X,
      MeasurePreserving (A (1/n.factorial : ℝ)) (μ : Measure X) μ := by
    obtain ⟨μ,h,_,p⟩ := exists_measurePreserving_probabilityMeasure
      (A.continuous_toFun (1/n.factorial : ℝ))
    exact ⟨⟨μ,p⟩,h⟩
  choose v hv using each
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.exists_mapClusterPt (u := v) (f := atTop) (by simp)
  have rat (r : ℚ) (g : BoundedContinuousFunction X ℝ) :
      (∫ x, g (A r x) ∂(μ : Measure X)) = ∫ x, g x ∂(μ : Measure X) := by
    have hc := isClosed_eq
      (ProbabilityMeasure.continuous_integral_continuousMap (g.compContinuous ⟨A r,A.continuous_toFun _⟩))
      (ProbabilityMeasure.continuous_integral_continuousMap g)
    apply hc.mem_of_mapClusterPt hμ
    filter_upwards [eventually_ge_atTop r.den] with n hn
    have hm : (v n : Measure X).map (A r) = (v n : Measure X) := by
      obtain ⟨k,hk⟩ := Nat.dvd_factorial r.den_pos hn
      have h0 : (k:ℝ) ≠ 0 := by
        have : k ≠ 0 := by intro h; simp [h,(Nat.factorial_pos n).ne'] at hk
        exact_mod_cast this
      have e : (r:ℝ) = ((r.num*(k:ℤ):ℤ):ℝ)*(1/(n.factorial:ℝ)) := by
        rw [Rat.cast_def,hk]
        push_cast
        rw [mul_one_div,mul_div_mul_right _ _ h0]
      rw [e]
      exact (time_mul A (hv n) _).map_eq
    change (∫ x, g (A r x) ∂(v n : Measure X)) = ∫ x, g x ∂(v n : Measure X)
    exact (integral_map (A.continuous_toFun (r:ℝ)).aemeasurable
      g.continuous.aestronglyMeasurable (μ := (v n : Measure X))).symm.trans (by rw [hm])
  obtain ⟨ν,hreg,hfin,eq⟩ := (μ : Measure X).exists_regular_eq_of_compactSpace
  have pr : IsProbabilityMeasure ν := by
    constructor
    rw [← ENNReal.toReal_eq_one_iff]
    change ν.real univ = 1
    simpa using (eq (BoundedContinuousFunction.const X 1)).symm
  refine ⟨ν,pr,hreg,fun t => ⟨(A.continuous_toFun _).measurable,?_⟩⟩
  have : (ν.map (A t)).Regular := by
    have := Measure.InnerRegularCompactLTTop.map_of_continuous (A.continuous_toFun t) (μ := ν)
    infer_instance
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  rw [integral_map (A.continuous_toFun t).aemeasurable (show AEStronglyMeasurable (fun x => g x) (ν.map (A t)) from g.continuous.aestronglyMeasurable)]
  have h : Continuous (fun u => ∫ x, g (A u x) ∂ν) := by
    simpa using continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun u x => g (A u x)) (g.continuous.comp A.cont') isCompact_univ
  refine congrFun (Rat.denseRange_cast.equalizer h (continuous_const (y := ∫ x, g x ∂ν)) ?_) t
  funext r
  change (∫ x, g (A r x) ∂ν) = ∫ x, g x ∂ν
  have e := eq (g.toBoundedContinuousFunction.compContinuous ⟨A r,A.continuous_toFun _⟩)
  change (∫ x, g (A r x) ∂(μ : Measure X)) = ∫ x, g (A r x) ∂ν at e
  exact e.symm.trans ((rat r g.toBoundedContinuousFunction).trans (eq g.toBoundedContinuousFunction))

end LiuLiuMath.CRC
