import AInputPaths
import AArithmetic
import Mathlib.Tactic

/-! Fixed actual expansion and digits. Supports are an independent argument
because Path depends only on expansion and digits; the final rule instantiates
the argument with the explicitly constructed geometric supports. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

abbrev AC : Label := (0,0)
abbrev AD : Label := (0,1)
abbrev BC : Label := (1,0)
abbrev BD : Label := (1,1)

def point (x y : ℝ) : P := ⟨x,y⟩
@[simp] theorem point_re (x y : ℝ) : (point x y).re = x := rfl
@[simp] theorem point_im (x y : ℝ) : (point x y).im = y := rfl

/-- The actual real-plane expansion. -/
def expansion : P ≃L[ℝ] P where
  toFun z := point (alpha*z.re) (beta*z.im)
  invFun z := point (alpha⁻¹*z.re) (beta⁻¹*z.im)
  left_inv z := by apply Complex.ext <;> simp [point,alpha_ne_zero,beta_ne_zero,mul_assoc]
  right_inv z := by apply Complex.ext <;> simp [point,alpha_ne_zero,beta_ne_zero,mul_assoc]
  map_add' z w := by apply Complex.ext <;> simp [point] <;> ring
  map_smul' a z := by apply Complex.ext <;> simp [point] <;> ring
  continuous_toFun := by
    have heq : (fun z : P => point (alpha*z.re) (beta*z.im)) =
        (fun z : P => (alpha:ℂ)*(z.re:ℂ)+(beta:ℂ)*(z.im:ℂ)*Complex.I) := by
      funext z
      apply Complex.ext <;> simp [point]
    rw [heq]
    fun_prop
  continuous_invFun := by
    have heq : (fun z : P => point (alpha⁻¹*z.re) (beta⁻¹*z.im)) =
        (fun z : P => (alpha⁻¹:ℂ)*(z.re:ℂ)+(beta⁻¹:ℂ)*(z.im:ℂ)*Complex.I) := by
      funext z
      apply Complex.ext <;> simp [point]
    rw [heq]
    fun_prop

@[simp] theorem expansion_re (z : P) : (expansion z).re = alpha*z.re := rfl
@[simp] theorem expansion_im (z : P) : (expansion z).im = beta*z.im := rfl

/-- Undoubled horizontal prefixes in the integer basis (1,alpha). -/
def hDigits (i : Fin 2) : Finset (Fin 2 × QR) :=
  if i=0 then {(0,(0,0)),(0,(0,1)),(1,(0,2))} else {(0,(0,0))}

/-- Child vertical type, height digit, and horizontal row offset. -/
def vDigits (j : Fin 2) : Finset (Fin 2 × (ℝ × ℤ)) :=
  if j=0 then {(0,(0,0)),(1,(beta,0))} else {(0,(0,1))}

def digitMap (e : (Fin 2 × QR) × (Fin 2 × (ℝ × ℤ))) : Tile :=
  ((e.1.1,e.2.1), point (2*eval alpha e.1.2+(e.2.2.2:ℝ)) e.2.2.1)

def digits (i : Label) : Finset Tile :=
  ((hDigits i.1) ×ˢ (vDigits i.2)).image digitMap

def rule (K : Label → Set P) : Rule where
  A := expansion
  K := K
  digits := digits

@[simp] theorem rule_A (K : Label → Set P) : (rule K).A = expansion := rfl
@[simp] theorem rule_digits (K : Label → Set P) (i : Label) :
    (rule K).digits i = digits i := rfl

theorem mem_digits {i : Label} {e : Tile} : e ∈ digits i ↔
    ∃ h ∈ hDigits i.1, ∃ v ∈ vDigits i.2, e = digitMap (h,v) := by
  simp only [digits,Finset.mem_image,Finset.mem_product]
  constructor
  · rintro ⟨⟨h,v⟩,⟨hh,hv⟩,he⟩
    exact ⟨h,hh,v,hv,he.symm⟩
  · rintro ⟨h,hh,v,hv,rfl⟩
    exact ⟨(h,v),⟨hh,hv⟩,rfl⟩

@[simp] theorem child_re (K : Label → Set P) (x : P) (e : Tile) :
    (child (rule K) x e).re = alpha*x.re+e.2.re := rfl
@[simp] theorem child_im (K : Label → Set P) (x : P) (e : Tile) :
    (child (rule K) x e).im = beta*x.im+e.2.im := rfl

theorem inflate_re (K : Label → Set P) (n : ℕ) (x : P) :
    (inflate (rule K) n x).re = alpha^n*x.re := by
  induction n with
  | zero => simp
  | succ n ih => rw [inflate_succ,rule_A,expansion_re,ih,pow_succ]; ring

theorem inflate_im (K : Label → Set P) (n : ℕ) (x : P) :
    (inflate (rule K) n x).im = beta^n*x.im := by
  induction n with
  | zero => simp
  | succ n ih => rw [inflate_succ,rule_A,expansion_im,ih,pow_succ]; ring

def vLength (j : Fin 2) : ℝ := if j=0 then beta else 1
@[simp] theorem vLength_C : vLength 0 = beta := by simp [vLength]
@[simp] theorem vLength_D : vLength 1 = 1 := by simp [vLength]

end Aperiodic76.Concrete
