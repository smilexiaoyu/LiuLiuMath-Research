import RBWidthBudget
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace RationalBase.Base

private theorem pr (b : Base) : 0<(b.p:ℝ) := Nat.cast_pos.mpr b.p_pos
private theorem qr (b : Base) : 0<(b.q:ℝ) := Nat.cast_pos.mpr b.q_pos
private theorem pqr (b : Base) : 0<(b.p:ℝ)-(b.q:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr b.qltp)
private theorem q1r (b : Base) : 0≤(b.q:ℝ)-1 :=
  sub_nonneg.mpr (Nat.one_le_cast.mpr (by have := b.qtwo; omega))

noncomputable def widthBound (b : Base) : ℝ := ((b.q:ℝ)-1)/((b.p:ℝ)-(b.q:ℝ))

noncomputable def widthWeight (b : Base) (d : Nat) (x : Int) : ℝ :=
  (b.q:ℝ)^d*(b.inverseWidth d x :ℝ)/(b.p:ℝ)^d

theorem widthBound_nonneg (b : Base) : 0≤b.widthBound :=
  div_nonneg (q1r b) (le_of_lt (pqr b))

theorem normalized_interval_estimate (b : Base) (d : Nat) (x y : Int) :
    (y:ℝ)-(x:ℝ)-b.widthBound ≤
        (b.q:ℝ)^d*((b.leftIter d y:ℝ)-(b.leftIter d x:ℝ))/(b.p:ℝ)^d ∧
      (b.q:ℝ)^d*((b.leftIter d y:ℝ)-(b.leftIter d x:ℝ))/(b.p:ℝ)^d ≤
        (y:ℝ)-(x:ℝ)+b.widthBound := by
  let P := (b.p:ℝ)^d
  let Q := (b.q:ℝ)^d
  let μ := (b.p:ℝ)-(b.q:ℝ)
  let e := (b.q:ℝ)-1
  let h := (b.leftIter d y:ℝ)-(b.leftIter d x:ℝ)
  let s := (y:ℝ)-(x:ℝ)
  have ppos : 0<P := pow_pos (pr b) _
  have qnon : 0≤Q := pow_nonneg (le_of_lt (qr b)) _
  have mpos : 0<μ := pqr b
  have enon : 0≤e := q1r b
  change s-b.widthBound≤Q*h/P ∧ Q*h/P≤s+b.widthBound
  have ha := b.inverse_endpoints_rounding_bound d x y
  unfold roundingBudget normalizedGap at ha
  have hr1 : -(e*(P-Q))≤μ*(Q*h-P*s) := by
    dsimp only [e,P,Q,μ,h,s]
    exact_mod_cast ha.1
  have hr2 : μ*(Q*h-P*s)≤e*(P-Q) := by
    dsimp only [e,P,Q,μ,h,s]
    exact_mod_cast ha.2
  have hr3 : e*(P-Q)≤e*P := mul_le_mul_of_nonneg_left (sub_le_self _ qnon) enon
  have hb : μ*b.widthBound=e := by
    change μ*(e/μ)=e
    field_simp [ne_of_gt mpos]
  constructor
  · apply (le_div_iff₀ ppos).2
    apply (mul_le_mul_iff_of_pos_left mpos).mp
    have eq : μ*((s-b.widthBound)*P)=μ*(P*s)-e*P := by
      rw [show μ*((s-b.widthBound)*P)=(μ*s-μ*b.widthBound)*P by ring, hb]
      ring
    rw [eq]
    linarith only [hr1,hr3]
  · apply (div_le_iff₀ ppos).2
    apply (mul_le_mul_iff_of_pos_left mpos).mp
    have eq : μ*((s+b.widthBound)*P)=μ*(P*s)+e*P := by
      rw [show μ*((s+b.widthBound)*P)=(μ*s+μ*b.widthBound)*P by ring,hb]
      ring
    rw [eq]
    linarith only [hr2,hr3]

theorem widthWeight_nonneg (b : Base) (d : Nat) (x : Int) :
    0≤b.widthWeight d x := by
  unfold widthWeight
  exact div_nonneg (mul_nonneg (pow_nonneg (le_of_lt (qr b)) _) (by exact_mod_cast
    (show 0≤b.inverseWidth d x from le_of_lt (b.inverseWidth_pos d x))))
    (pow_nonneg (le_of_lt (pr b)) _)

theorem widthWeight_at_most (b : Base) (d : Nat) (x : Int) :
    b.widthWeight d x≤1+b.widthBound := by
  have h := (b.normalized_interval_estimate d x (x+1)).2
  unfold widthWeight inverseWidth
  push_cast at h ⊢
  linarith only [h]

theorem sum_widthWeights (b : Base) (d J : Nat) (x : Int) :
    (∑ k ∈ Finset.range J, b.widthWeight d (x+(k:Int)+1))=
      (b.q:ℝ)^d*((b.leftIter d (x+(J:Int)+1):ℝ)-(b.leftIter d (x+1):ℝ))/(b.p:ℝ)^d := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    unfold widthWeight inverseWidth
    push_cast
    have e : x+((J:Int)+1)+1=x+(J:Int)+1+1 := by omega
    rw [e]
    ring

theorem sum_widthWeights_lower (b : Base) (d J : Nat) (x : Int) :
    (J:ℝ)-b.widthBound≤∑ k ∈ Finset.range J,b.widthWeight d (x+(k:Int)+1) := by
  rw [b.sum_widthWeights]
  have h := (b.normalized_interval_estimate d (x+1) (x+(J:Int)+1)).1
  push_cast at h
  linarith only [h]

/-- The finite density need not have a pointwise lower bound independent of d.
Its shifted minima have enough total mass uniformly in depth. -/
theorem width_overlap (b : Base) (d J : Nat) (x : Int) :
    (((J:ℝ)-b.widthBound)/(1+b.widthBound))*b.widthWeight d x ≤
      ∑ k ∈ Finset.range J,
        min (b.widthWeight d x) (b.widthWeight d (x+(k:Int)+1)) := by
  let u := b.widthWeight d x
  let C := 1+b.widthBound
  have hc : 0<C := by dsimp [C]; have := b.widthBound_nonneg; linarith
  have hu : 0≤u := b.widthWeight_nonneg d x
  have umax : u≤C := b.widthWeight_at_most d x
  calc
    _ = (u/C)*((J:ℝ)-b.widthBound) := by change (((J:ℝ)-b.widthBound)/C)*u = _; ring
    _ ≤ (u/C)*∑ k ∈ Finset.range J,b.widthWeight d (x+(k:Int)+1) :=
      mul_le_mul_of_nonneg_left (b.sum_widthWeights_lower d J x) (div_nonneg hu (le_of_lt hc))
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      let v := b.widthWeight d (x+(k:Int)+1)
      have hv : 0≤v := b.widthWeight_nonneg d _
      have vmax : v≤C := b.widthWeight_at_most d _
      change (u/C)*v≤min u v
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hc).mpr
      by_cases huv : u≤v
      · rw [min_eq_left huv]
        exact mul_le_mul_of_nonneg_left vmax hu
      · rw [min_eq_right (le_of_not_ge huv)]
        rw [mul_comm u v]
        exact mul_le_mul_of_nonneg_left umax hv

#print axioms normalized_interval_estimate
#print axioms width_overlap
end RationalBase.Base

