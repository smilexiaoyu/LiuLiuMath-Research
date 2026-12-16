import Mathlib

/-! Standard positive-phase Tetranacci in the original coordinate plane.
The root is selected by an exact intermediate-value proof, never a Float. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 2000000

abbrev R4 := Fin 4 → ℝ
abbrev Z4 := Fin 4 → ℤ

def reciprocalPolynomial (t : ℝ) : ℝ := t^4+t^3+t^2+t-1

theorem reciprocal_exists : ∃ t : ℝ,
    t ∈ Icc (518790063675/10^12) (518790063676/10^12) ∧ reciprocalPolynomial t=0 := by
  have hc : Continuous reciprocalPolynomial := by unfold reciprocalPolynomial; fun_prop
  apply intermediate_value_Icc
    (by norm_num : (518790063675/10^12 : ℝ) ≤ 518790063676/10^12)
    hc.continuousOn
  constructor <;> norm_num [reciprocalPolynomial]

def b : ℝ := Classical.choose reciprocal_exists

theorem b_spec : b ∈ Icc (518790063675/10^12) (518790063676/10^12) ∧
    reciprocalPolynomial b=0 := Classical.choose_spec reciprocal_exists

theorem b_lower : (518790063675/10^12 : ℝ) ≤ b := b_spec.1.1

theorem b_upper : b ≤ (518790063676/10^12 : ℝ) := b_spec.1.2

theorem b_quartic : b^4+b^3+b^2+b=1 := by
  have hh := b_spec.2
  unfold reciprocalPolynomial at hh
  linarith

theorem b_pos : 0<b := lt_of_lt_of_le (by norm_num) b_lower

theorem b_ne_zero : b ≠ 0 := ne_of_gt b_pos

theorem half_lt_b : (1/2 : ℝ)<b := lt_of_lt_of_le (by norm_num) b_lower

theorem b_lt_one : b<1 := lt_of_le_of_lt b_upper (by norm_num)

def beta : ℝ := 1+b+b^2+b^3

theorem beta_mul_b : beta*b=1 := by dsimp [beta]; nlinarith [b_quartic]

theorem beta_eq_inv : beta=b⁻¹ := by
  apply mul_right_cancel₀ b_ne_zero
  rw [beta_mul_b,inv_mul_cancel₀ b_ne_zero]

theorem beta_gt_one : 1<beta := by
  dsimp [beta]
  nlinarith [b_pos,pow_pos b_pos 3,sq_nonneg b]

theorem beta_lt_two : beta<2 := by nlinarith [half_lt_b,beta_mul_b,beta_gt_one]

theorem beta_quartic : beta^4-beta^3-beta^2-beta-1=0 := by
  apply mul_right_cancel₀ (pow_ne_zero 4 b_ne_zero)
  calc
    (beta^4-beta^3-beta^2-beta-1)*b^4 =
        (beta*b)^4-(beta*b)^3*b-(beta*b)^2*b^2-(beta*b)*b^3-b^4 := by ring
    _ = 0*b^4 := by rw [beta_mul_b]; nlinarith [b_quartic]

def total (x : R4) : ℝ := x 0+x 1+x 2+x 3

def perron : R4 := ![b,b^2,b^3,b^4]

def M (x : R4) : R4 := ![total x,x 0,x 1,x 2]

def N (x : R4) : R4 := ![x 1,x 2,x 3,x 0-x 1-x 2-x 3]

def P (x : R4) : R4 := x-total x • perron

def stablePlane : Set R4 := {x | total x=0}

abbrev Plane := stablePlane

def H (x : R4) : R4 := P (M x)

def e0 : R4 := ![1,0,0,0]

def v : R4 := P e0

def latticeVec (q : Z4) : R4 := fun i => (q i : ℝ)

def IsA3 (q : Z4) : Prop := q 0+q 1+q 2+q 3=0

theorem total_add (x y : R4) : total (x+y)=total x+total y := by simp [total]; ring

theorem total_smul (r : ℝ) (x : R4) : total (r • x)=r*total x := by simp [total]; ring

theorem total_perron : total perron=1 := by simp [total,perron]; linarith [b_quartic]

theorem M_add (x y : R4) : M (x+y)=M x+M y := by
  ext i; fin_cases i <;> simp [M,total] <;> ring

theorem M_smul (r : ℝ) (x : R4) : M (r • x)=r • M x := by
  ext i; fin_cases i <;> simp [M,total] <;> ring

theorem P_add (x y : R4) : P (x+y)=P x+P y := by
  ext i; simp [P,total_add]; ring

theorem P_smul (r : ℝ) (x : R4) : P (r • x)=r • P x := by
  ext i; simp [P,total_smul]; ring

@[simp] theorem P_zero : P 0=0 := by ext i; simp [P,total]

theorem total_P (x : R4) : total (P x)=0 := by
  have he : total (P x)=total x-total x*total perron := by
    simp [total,P]
    ring
  rw [he,total_perron]
  ring

theorem P_eq_self {x : R4} (hx : total x=0) : P x=x := by simp [P,hx]

theorem P_idem (x : R4) : P (P x)=P x := P_eq_self (total_P x)

theorem M_perron : M perron=beta • perron := by
  ext i
  fin_cases i
  · change total perron=beta*b
    rw [total_perron,beta_mul_b]
  · simp [M,perron]
    nlinarith [congrArg (fun r : ℝ => r*b) beta_mul_b]
  · simp [M,perron]
    nlinarith [congrArg (fun r : ℝ => r*b^2) beta_mul_b]
  · simp [M,perron]
    nlinarith [congrArg (fun r : ℝ => r*b^3) beta_mul_b]

theorem P_sub (x y : R4) : P (x-y)=P x-P y := by
  ext i
  simp [P,total]
  ring

theorem M_sub (x y : R4) : M (x-y)=M x-M y := by
  ext i; fin_cases i <;> simp [M,total] <;> ring

theorem P_perron : P perron=0 := by simp [P,total_perron]

theorem H_P (x : R4) : H (P x)=H x := by
  unfold H P at ⊢
  change P (M (x-total x • perron))=P (M x)
  rw [M_sub,M_smul,M_perron,P_sub,P_smul,P_smul,P_perron]
  simp

theorem H_add (x y : R4) : H (x+y)=H x+H y := by simp [H,M_add,P_add]

theorem H_smul (r : ℝ) (x : R4) : H (r • x)=r • H x := by simp [H,M_smul,P_smul]

@[simp] theorem H_zero : H 0=0 := by
  ext i
  fin_cases i <;> simp [H,P,M,total]

theorem H_mem_plane (x : R4) : H x ∈ stablePlane := total_P (M x)

theorem H_iterate_P (n : ℕ) (x : R4) : (H^[n]) (P x)=P ((M^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,H_P]; rfl

theorem continuous_P : Continuous P := by unfold P total perron; fun_prop

theorem continuous_M : Continuous M := by unfold M total; fun_prop

theorem continuous_H : Continuous H := continuous_P.comp continuous_M

def Hlinear : R4 →ₗ[ℝ] R4 where
  toFun := H
  map_add' := H_add
  map_smul' r x := H_smul r x

def Hcontinuous : R4 →L[ℝ] R4 := ⟨Hlinear,continuous_H⟩

theorem M_N (x : R4) : M (N x)=x := by
  ext i; fin_cases i <;> simp [M,N,total] <;> ring

theorem N_M (x : R4) : N (M x)=x := by
  ext i; fin_cases i <;> simp [M,N,total] <;> ring

theorem latticeVec_mem {q : Z4} (hq : IsA3 q) : latticeVec q ∈ stablePlane := by
  change (q 0 : ℝ)+q 1+q 2+q 3=0
  exact_mod_cast hq

end RauzyN4
