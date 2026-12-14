import LiuLiuMath.CRC.ProperRewrite

/-! # The physical lengths of the return substitution -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open List
variable {A : Type} {S : RealSubstitution A} {a : A}
  {n : ℕ} {P : List A} {τ : S.Returns a → List (S.Returns a)}

lemma prefix_transfer
    (eq : ∀ i, P ++ (τ i).flatMap decode = (decode i).flatMap (blockWord S.σ n) ++ P)
    (w : List (S.Returns a)) :
    P ++ (w.flatMap τ).flatMap decode = (w.flatMap decode).flatMap (blockWord S.σ n) ++ P := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [flatMap_cons,flatMap_append,← append_assoc,eq,append_assoc,ih,flatMap_cons,
      flatMap_append,append_assoc]

lemma physical_total (S : RealSubstitution A) (n : ℕ) (w : List A) :
    total S.ℓ (w.flatMap (blockWord S.σ n)) = S.ρ ^ n * total S.ℓ w := by
  induction w with
  | nil => simp [total]
  | cons a w ih => rw [flatMap_cons,total_join,physical_block,ih,total,mul_add]

def returnLength (i : S.Returns a) := total S.ℓ (decode i)

lemma return_pos (i : S.Returns a) : 0 < returnLength i := by
  have nn (w : List A) : 0 ≤ total S.ℓ w := by
    induction w with
    | nil => exact le_rfl
    | cons j w ih => exact add_nonneg (S.pos j).le ih
  exact add_pos_of_pos_of_nonneg (S.pos a) (nn i.val)

lemma return_total (w : List (S.Returns a)) :
    total returnLength w = total S.ℓ (w.flatMap decode) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [total,flatMap_cons,total_join,ih];rfl

def returnSub
    (eq : ∀ i, P ++ (τ i).flatMap decode = (decode i).flatMap (blockWord S.σ n) ++ P) :
    RealSubstitution (S.Returns a) where
  ℓ := returnLength
  pos := return_pos
  σ := τ
  ρ := S.ρ^n
  positive := pow_pos S.positive n
  lengths i := by
    have h := congrArg (total S.ℓ) (eq i)
    rw [total_join,total_join,physical_total,add_comm (total S.ℓ P)] at h
    rw [return_total]
    exact add_right_cancel h

end LiuLiuMath.CRC.RealSubstitution
