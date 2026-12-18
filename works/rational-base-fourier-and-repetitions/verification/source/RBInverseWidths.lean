import RBDigitKernel

namespace RationalBase.Base

private theorem p_int_pos (b : Base) : 0<(b.p:Int) := by have := b.p_pos; omega
private theorem q_int_pos (b : Base) : 0<(b.q:Int) := by have := b.q_pos; omega

/-- The same Euclidean quotient but extended to all signed integers. -/
def quotientZ (b : Base) (x : Int) : Int := ((b.q:Int)*x)/(b.p:Int)

/-- Signed ceiling of p*y/q via the negative of a signed floor. -/
def leftCut (b : Base) (y : Int) : Int := -((-((b.p:Int)*y))/(b.q:Int))

theorem quotient_leftCut_adjunction (b : Base) (x y : Int) :
    y≤b.quotientZ x ↔ b.leftCut y≤x := by
  unfold quotientZ leftCut
  rw [Int.le_ediv_iff_mul_le b.p_int_pos]
  rw [show (-((-((b.p:Int)*y))/(b.q:Int))≤x) ↔ (-x≤(-((b.p:Int)*y))/(b.q:Int)) by omega]
  rw [Int.le_ediv_iff_mul_le b.q_int_pos, Int.neg_mul, Int.mul_comm y, Int.mul_comm x]
  omega

def leftIter (b : Base) : Nat → Int → Int
  | 0, y => y
  | d+1, y => b.leftCut (leftIter b d y)

def parentZ (b : Base) : Nat → Int → Int
  | 0, x => x
  | d+1, x => parentZ b d (b.quotientZ x)

theorem parent_leftIter_adjunction (b : Base) (d : Nat) (x y : Int) :
    y≤b.parentZ d x ↔ b.leftIter d y≤x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    change y≤b.parentZ d (b.quotientZ x) ↔ b.leftCut (b.leftIter d y)≤x
    exact (ih (b.quotientZ x)).trans (b.quotient_leftCut_adjunction x (b.leftIter d y))

/-- Exact, signed inverse interval for d consecutive digit removals. -/
theorem parentZ_fiber (b : Base) (d : Nat) (x y : Int) :
    b.parentZ d x=y ↔ b.leftIter d y≤x ∧ x<b.leftIter d (y+1) := by
  have a := b.parent_leftIter_adjunction d x y
  have c := b.parent_leftIter_adjunction d x (y+1)
  constructor
  · intro h
    have h1 : y≤b.parentZ d x := by omega
    have h2 : ¬ y+1≤b.parentZ d x := by omega
    exact ⟨a.mp h1, by
      have hn : ¬ b.leftIter d (y+1)≤x := fun h => h2 (c.mpr h)
      omega⟩
  · rintro ⟨ha,hc⟩
    have hp := a.mpr ha
    have hn : ¬ y+1≤b.parentZ d x := by
      intro hh
      have := c.mp hh
      omega
    omega

theorem leftCut_rounding (b : Base) (y : Int) :
    0≤(b.q:Int)*b.leftCut y-(b.p:Int)*y ∧
      (b.q:Int)*b.leftCut y-(b.p:Int)*y≤(b.q:Int)-1 := by
  unfold leftCut
  rw [Int.mul_neg]
  have he := Int.emod_add_mul_ediv (-((b.p:Int)*y)) (b.q:Int)
  have hn := Int.emod_nonneg (-((b.p:Int)*y)) (show (b.q:Int)≠0 by have := b.q_int_pos; omega)
  have hl := Int.emod_lt_of_pos (-((b.p:Int)*y)) b.q_int_pos
  omega

theorem difference_one_step_rounding (b : Base) (u v : Int) :
    -((b.q:Int)-1)≤(b.q:Int)*(b.leftCut v-b.leftCut u)-(b.p:Int)*(v-u) ∧
      (b.q:Int)*(b.leftCut v-b.leftCut u)-(b.p:Int)*(v-u)≤(b.q:Int)-1 := by
  rw [Int.mul_sub, Int.mul_sub]
  have ha := b.leftCut_rounding u
  have hb := b.leftCut_rounding v
  omega

theorem leftCut_stride (b : Base) (y j : Int) :
    b.leftCut (y+(b.q:Int)*j)=b.leftCut y+(b.p:Int)*j := by
  unfold leftCut
  have he : -((b.p:Int)*(y+(b.q:Int)*j)) =
      -((b.p:Int)*y)+(-((b.p:Int)*j))*(b.q:Int) := by
    rw [Int.mul_add, Int.neg_add, Int.neg_mul,
      Int.mul_comm ((b.p:Int)*j) (b.q:Int), Int.mul_left_comm (b.p:Int) (b.q:Int) j]
  rw [he, Int.add_mul_ediv_right _ _ (show (b.q:Int)≠0 by have := b.q_int_pos; omega)]
  omega

theorem leftIter_stride (b : Base) (d : Nat) (y j : Int) :
    b.leftIter d (y+(b.q:Int)^d*j)=b.leftIter d y+(b.p:Int)^d*j := by
  induction d generalizing y j with
  | zero => simp [leftIter]
  | succ d ih =>
    rw [Int.pow_succ, Int.mul_assoc]
    change b.leftCut (b.leftIter d (y+(b.q:Int)^d*((b.q:Int)*j))) =
      b.leftCut (b.leftIter d y)+(b.p:Int)^(d+1)*j
    rw [ih, Int.mul_left_comm ((b.p:Int)^d) b.q, b.leftCut_stride, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm (b.p:Int)]

/-- Width as a signed endpoint difference; this identity exhibits period q^d. -/
def inverseWidth (b : Base) (d : Nat) (y : Int) : Int :=
  b.leftIter d (y+1)-b.leftIter d y

theorem inverseWidth_period (b : Base) (d : Nat) (y j : Int) :
    b.inverseWidth d (y+(b.q:Int)^d*j)=b.inverseWidth d y := by
  unfold inverseWidth
  rw [show y+(b.q:Int)^d*j+1=(y+1)+(b.q:Int)^d*j by omega,
    b.leftIter_stride, b.leftIter_stride]
  omega


theorem quotientZ_cut (b : Base) (y : Int) : b.quotientZ (b.leftCut y)=y := by
  have lo : y≤b.quotientZ (b.leftCut y) :=
    (b.quotient_leftCut_adjunction (b.leftCut y) y).mpr (by omega)
  have hi : b.quotientZ (b.leftCut y)<y+1 := by
    unfold quotientZ
    apply (Int.ediv_lt_iff_lt_mul b.p_int_pos).2
    rw [Int.add_mul, Int.one_mul, Int.mul_comm y]
    have hr := (b.leftCut_rounding y).2
    have hp := b.qltp
    omega
  omega

theorem leftCut_mono (b : Base) {y z : Int} (h : y≤z) : b.leftCut y≤b.leftCut z := by
  apply (b.quotient_leftCut_adjunction _ _).mp
  rw [b.quotientZ_cut]
  exact h

theorem leftCut_zero (b : Base) : b.leftCut 0=0 := by simp [leftCut]

theorem quotient_surjective (b : Base) (y : Nat) : ∃ n, b.quotient n=y := by
  let c := b.leftCut (y:Int)
  have cpos : 0≤c := by
    have h := b.leftCut_mono (y:=0) (z:=(y:Int)) (by omega)
    rwa [b.leftCut_zero] at h
  have hcast : (c.toNat:Int)=c := by rw [Int.ofNat_toNat, Int.max_eq_left cpos]
  have hquot (n : Nat) : (b.quotient n:Int)=b.quotientZ (n:Int) := by
    simp [quotient, quotientZ]
  have h := b.quotientZ_cut (y:Int)
  have hh : (b.quotient c.toNat:Int)=(y:Int) := by
    rw [hquot, hcast]
    exact h
  exact ⟨c.toNat, by omega⟩

#print axioms quotient_surjective
#print axioms parentZ_fiber
#print axioms difference_one_step_rounding
#print axioms inverseWidth_period

end RationalBase.Base

