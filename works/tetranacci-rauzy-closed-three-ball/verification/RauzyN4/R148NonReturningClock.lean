import RauzyN4.R148NonReturningCuts
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing

/-! A continuous scalar clock whose fibers are EXACTLY those of a
non-returning metric path. Countably many true compact-image cuts are summed
with positive summable weights. This proves the reparametrization input,
not a dimensional assertion about an arbitrary continuous path image. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148NonReturningClock
open R148PathParameterErasure R148NonReturningCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {X : Type*} [MetricSpace X]

theorem exists_exact_clock (g : C(I,X)) (hg : NonReturning g) :
    ∃ u : C(I,ℝ), Monotone u ∧ ∀ s t : I, u s = u t ↔ g s = g t := by
  classical
  let r : ℕ → I := TopologicalSpace.denseSeq I
  have hr : DenseRange r := TopologicalSpace.denseRange_denseSeq I
  let a (n : ℕ) := r (Nat.unpair n).1
  let b (n : ℕ) := r (Nat.unpair n).2
  let valid (n : ℕ) : Prop := a n < b n ∧ g (a n) ≠ g (b n)
  have cuts (n : ℕ) : ∃ φ : C(I,ℝ),
      (∀ t, φ t ∈ Icc (0 : ℝ) 1) ∧ Monotone φ ∧
      (∀ s t, g s = g t → φ s = φ t) ∧
      (valid n → (∀ t, t ≤ a n → φ t = 0) ∧ (∀ t, b n ≤ t → φ t = 1)) := by
    by_cases hv : valid n
    · obtain ⟨φ,hφ,hm,hfiber,ha,hb⟩ := exists_ordered_cut g hg hv.1 hv.2
      exact ⟨φ,hφ,hm,hfiber,fun _ => ⟨ha,hb⟩⟩
    · exact ⟨ContinuousMap.const I 0,fun _ => ⟨le_rfl,zero_le_one⟩,
        fun _ _ _ => le_rfl,fun _ _ _ => rfl,fun h => (hv h).elim⟩
  choose φ hbound hmono hfiber hcut using cuts
  let w : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  have hwpos (n : ℕ) : 0 < w n := pow_pos (by norm_num) _
  have hw : Summable w := summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)
  have hterm (n : ℕ) (t : I) : ‖w n * φ n t‖ ≤ w n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hwpos n).le (hbound n t).1)]
    exact (mul_le_mul_of_nonneg_left (hbound n t).2 (hwpos n).le).trans_eq (mul_one _)
  have hsum (t : I) : Summable (fun n => w n * φ n t) :=
    hw.of_norm_bounded (fun n => hterm n t)
  let u : C(I,ℝ) := ⟨fun t => ∑' n, w n * φ n t,
    continuous_tsum (fun n => continuous_const.mul (φ n).continuous) hw hterm⟩
  have hum : Monotone u := by
    intro s t hst
    exact (hsum s).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (hmono n hst) (hwpos n).le) (hsum t)
  have hsame (s t : I) (he : g s = g t) : u s = u t := by
    apply tsum_congr
    intro n
    exact congrArg (fun x : ℝ => w n * x) (hfiber n s t he)
  have hstrict {s t : I} (hst : s < t) (hne : g s ≠ g t) : u s < u t := by
    obtain ⟨i,j,hsi,hij,hjt,hijg⟩ := exists_internal_samples g r hr hst hne
    let n := Nat.pair i j
    have ha : a n = r i := by simp [a,n,Nat.unpair_pair]
    have hb : b n = r j := by simp [b,n,Nat.unpair_pair]
    have hv : valid n := by simpa only [valid,ha,hb] using And.intro hij hijg
    have hφs : φ n s = 0 := (hcut n hv).1 s (ha.symm ▸ hsi.le)
    have hφt : φ n t = 1 := (hcut n hv).2 t (hb.symm ▸ hjt.le)
    have hd : w n * φ n s < w n * φ n t := by
      rw [hφs,hφt,mul_zero,mul_one]
      exact hwpos n
    exact Summable.tsum_lt_tsum
      (fun k => mul_le_mul_of_nonneg_left (hmono k hst.le) (hwpos k).le)
      hd (hsum s) (hsum t)
  refine ⟨u,hum,?_⟩
  intro s t
  constructor
  · intro he
    by_contra hne
    rcases lt_trichotomy s t with hst | hst | hts
    · exact (hstrict hst hne).ne he
    · exact hne (congrArg g hst)
    · exact (hstrict hts (Ne.symm hne)).ne he.symm
  · exact hsame s t

end RauzyN4.R148NonReturningClock
