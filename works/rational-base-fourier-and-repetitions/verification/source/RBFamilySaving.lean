import RBUniformSaving

open scoped BigOperators
namespace RationalBase

/-- A common exponent independent of all parameters; the implied
constant is allowed to depend on the first parameter only. -/
def HasFamilySaving {P T : Type*} (F : P→T→Nat→Nat→ℂ) : Prop :=
  ∃ η : ℝ,0<η ∧ η≤1/2 ∧ ∀ p : P,∃ C : ℝ,0≤C ∧
    ∀ t : T,∀ X L : Nat,0<L → ‖F p t X L‖≤C*(L:ℝ)^(1-η)

namespace HasFamilySaving

variable {P T : Type*}

theorem of_bound {F : P→T→Nat→Nat→ℂ} (η : ℝ) (hη : 0<η) (hη' : η≤1/2)
    (h : ∀ p : P,∃ C : ℝ,0≤C ∧
      ∀ t : T,∀ X L : Nat,0<L → ‖F p t X L‖≤C*(L:ℝ)^(1-η)) :
    HasFamilySaving F := ⟨η,hη,hη',h⟩

theorem add {F G : P→T→Nat→Nat→ℂ} (hF : HasFamilySaving F) (hG : HasFamilySaving G) :
    HasFamilySaving (fun p t X L => F p t X L+G p t X L) := by
  obtain ⟨η,hη,hη',hF⟩ := hF
  obtain ⟨δ,hδ,hδ',hG⟩ := hG
  let e := min η δ
  refine ⟨e,lt_min hη hδ,(min_le_left _ _).trans hη',fun p=>?_⟩
  obtain ⟨C,hC,hc⟩ := hF p
  obtain ⟨D,hD,hd⟩ := hG p
  refine ⟨C+D,add_nonneg hC hD,fun t X L hL=>?_⟩
  have hL' : (1:ℝ)≤L := Nat.one_le_cast.mpr hL
  have a := (hc t X L hL).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL' (sub_le_sub_left (show e≤η from min_le_left _ _) _)) hC)
  have b := (hd t X L hL).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL' (sub_le_sub_left (show e≤δ from min_le_right _ _) _)) hD)
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add a b)

theorem multiply {F : P→T→Nat→Nat→ℂ} (hF : HasFamilySaving F) (u : P→T→ℂ)
    (h : ∀ p,∃ M : ℝ,0≤M ∧ ∀ t,‖u p t‖≤M) :
    HasFamilySaving (fun p t X L => u p t*F p t X L) := by
  obtain ⟨η,hη,hη',hF⟩ := hF
  refine ⟨η,hη,hη',fun p=>?_⟩
  obtain ⟨C,hC,hF⟩ := hF p
  obtain ⟨M,hM,h⟩ := h p
  refine ⟨M*C,mul_nonneg hM hC,fun t X L hL=>?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (h t) (hF t X L hL) (norm_nonneg _) hM

theorem sum {I : Type*} (s : Finset I) (F : I → P→T→Nat→Nat→ℂ)
    (h : ∀ j∈s,HasFamilySaving (F j)) :
    HasFamilySaving (fun p t X L => ∑ j∈s,F j p t X L) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨1/2,by norm_num,le_rfl,fun _=>⟨0,le_rfl,by simp⟩⟩
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact add (h j (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

#print axioms sum
end HasFamilySaving
end RationalBase
