import RauzyN4.PeriodicStars

/-! The original stable action is invertible on its original plane. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 2000000

def G (x : R4) : R4 := P (N x)

theorem N_add (x y : R4) : N (x+y)=N x+N y := by
  ext i; fin_cases i <;> simp [N] <;> ring

theorem N_sub (x y : R4) : N (x-y)=N x-N y := by
  ext i; fin_cases i <;> simp [N] <;> ring

theorem N_smul (r : ℝ) (x : R4) : N (r • x)=r • N x := by
  ext i; fin_cases i <;> simp [N] <;> ring

theorem N_perron : N perron=b • perron := by
  apply_fun M using (Function.LeftInverse.injective N_M)
  rw [M_smul,M_perron,M_N,smul_smul]
  rw [mul_comm,beta_mul_b,one_smul]

theorem G_P (x : R4) : G (P x)=G x := by
  change P (N (x-total x • perron))=P (N x)
  rw [N_sub,N_smul,N_perron,P_sub,P_smul,P_smul,P_perron]
  simp

theorem H_G (x : R4) : H (G x)=P x := by rw [G,H_P,H,M_N]

theorem G_H (x : R4) : G (H x)=P x := by rw [H,G_P,G,N_M]

theorem H_injective_on_plane {x y : R4} (hx : x ∈ stablePlane) (hy : y ∈ stablePlane)
    (he : H x=H y) : x=y := by
  have h := congrArg G he
  rwa [G_H,G_H,P_eq_self hx,P_eq_self hy] at h

theorem G_mem_plane (x : R4) : G x ∈ stablePlane := total_P _

theorem continuous_N : Continuous N := by unfold N; fun_prop

theorem continuous_G : Continuous G := continuous_P.comp continuous_N

def stableAction : stablePlane ≃ₜ stablePlane where
  toFun x := ⟨H x,H_mem_plane x⟩
  invFun x := ⟨G x,G_mem_plane x⟩
  left_inv x := by apply Subtype.ext; exact (G_H x).trans (P_eq_self x.property)
  right_inv x := by apply Subtype.ext; exact (H_G x).trans (P_eq_self x.property)
  continuous_toFun := (continuous_H.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_G.comp continuous_subtype_val).subtype_mk _

theorem code_tail_step (d : Digits) (n : ℕ) :
    originalCode (drop n d)=(if d n then (1 : ℝ) else 0) • v+
      H (originalCode (drop (n+1) d)) := by
  have he : drop n d=cons (d n) (drop (n+1) d) := by
    funext k
    cases k with
    | zero => simp [drop,cons]
    | succ k => simp [drop,cons]; congr 1; omega
  rw [he,code_cons]

end RauzyN4
