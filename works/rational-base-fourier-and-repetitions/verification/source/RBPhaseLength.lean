import RBBezout
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

namespace RationalBase

noncomputable def unitPhases : Subgroup ℂˣ where
  carrier := {z | ‖(z:ℂ)‖=1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change ‖(x:ℂ)*(y:ℂ)‖=1
    change ‖(x:ℂ)‖=1 at hx
    change ‖(y:ℂ)‖=1 at hy
    rw [norm_mul,hx,hy,mul_one]
  inv_mem' := by
    intro x hx
    change ‖((x⁻¹:ℂˣ):ℂ)‖=1
    change ‖(x:ℂ)‖=1 at hx
    rw [Units.val_inv_eq_inv_val,norm_inv,hx,inv_one]

abbrev UnitPhase := ↥unitPhases

noncomputable def phaseValue (g : UnitPhase) : ℂ := (g.val:ℂ)

private theorem phaseValue_mul (g h : UnitPhase) :
    phaseValue (g*h)=phaseValue g*phaseValue h := rfl

private theorem phaseValue_one : phaseValue 1=1 := rfl

private theorem phaseValue_norm (g : UnitPhase) : ‖phaseValue g‖=1 := g.property

noncomputable def phaseLength (g : UnitPhase) : ℝ := ‖1-phaseValue g‖

theorem phaseLength_mul (g h : UnitPhase) :
    phaseLength (g*h)≤phaseLength g+phaseLength h := by
  unfold phaseLength
  rw [phaseValue_mul]
  rw [show 1-phaseValue g*phaseValue h=1-phaseValue g+phaseValue g*(1-phaseValue h) by ring]
  calc
    _ ≤ ‖1-phaseValue g‖+‖phaseValue g*(1-phaseValue h)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul,phaseValue_norm,one_mul]

theorem phaseLength_inv (g : UnitPhase) : phaseLength g⁻¹=phaseLength g := by
  have hm : (phaseValue g⁻¹)*phaseValue g=1 := by rw [← phaseValue_mul,inv_mul_cancel,phaseValue_one]
  unfold phaseLength
  rw [show 1-(phaseValue g⁻¹)=(phaseValue g⁻¹)*(phaseValue g-1) by rw [mul_sub,hm,mul_one],
    norm_mul,phaseValue_norm,one_mul,norm_sub_rev]

theorem phaseLength_pow (g : UnitPhase) (a : Nat) :
    phaseLength (g^a)≤(a:ℝ)*phaseLength g := by
  induction a with
  | zero => simp [phaseLength,phaseValue_one]
  | succ a ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (phaseLength_mul _ _).trans (add_le_add ih le_rfl)

theorem phaseLength_zpow (g : UnitPhase) (a : Int) :
    phaseLength (g^a)≤(a.natAbs:ℝ)*phaseLength g := by
  cases a with
  | ofNat n => simpa using phaseLength_pow g n
  | negSucc n => simpa [zpow_negSucc,phaseLength_inv] using phaseLength_pow g (n+1)

/-- Quantitative gap in the phase increments, as an exact weighted sum bound.
A fixed finite bank works for every unit complex number. -/
theorem finite_gap_bank (b : Base) (hc : Nat.Coprime b.p b.q) (k : Nat) (hk : 0<k) :
    ∃ terms : List (Nat × Int), ∀ ω : UnitPhase,
      phaseLength (ω^(b.p-b.q))≤
        (terms.map (fun w => (w.2.natAbs:ℝ)*phaseLength (ω^(actualDifference b k w.1)))).sum := by
  obtain ⟨t,ht⟩ := actual_finite_bezout b hc k hk
  refine ⟨t,fun ω => ?_⟩
  have hs (l : List (Nat × Int)) :
      phaseLength (ω^((l.map (fun w => w.2*actualDifference b k w.1)).sum)) ≤
        (l.map (fun w => (w.2.natAbs:ℝ)*phaseLength (ω^(actualDifference b k w.1)))).sum := by
    induction l with
    | nil => simp [phaseLength,phaseValue_one]
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [zpow_add]
      apply (phaseLength_mul _ _).trans
      apply add_le_add _ ih
      rw [Int.mul_comm a.2,zpow_mul]
      exact phaseLength_zpow _ _
  have ht' := hs t
  rw [ht,← Int.ofNat_sub (Nat.le_of_lt b.qltp),zpow_natCast] at ht'
  exact ht'

#print axioms finite_gap_bank

end RationalBase

