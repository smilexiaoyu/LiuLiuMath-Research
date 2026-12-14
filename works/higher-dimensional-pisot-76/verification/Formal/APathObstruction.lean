import AConcrete

/-! All genuine digit paths are covered. Equal physical heights recover the
same vertical row offset; an odd horizontal algebraic displacement remains. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

theorem vLength_pos (j : Fin 2) : 0 < vLength j := by
  fin_cases j
  · simpa using beta_pos
  · norm_num [vLength]

theorem v_digit_bounds {j : Fin 2} {e : Fin 2 × (ℝ × ℤ)}
    (he : e ∈ vDigits j) :
    0 ≤ e.2.1 ∧ e.2.1+vLength e.1 ≤ beta*vLength j := by
  fin_cases j
  · simp [vDigits] at he
    rcases he with rfl | rfl <;> constructor <;>
      norm_num [vLength] <;> nlinarith [beta_sq,one_lt_beta]
  · simp [vDigits] at he
    subst e
    simp [vLength]

theorem v_digit_unique {j : Fin 2} {e f : Fin 2 × (ℝ × ℤ)}
    (he : e ∈ vDigits j) (hf : f ∈ vDigits j) {t : ℝ}
    (hte : e.2.1 ≤ t ∧ t < e.2.1+vLength e.1)
    (htf : f.2.1 ≤ t ∧ t < f.2.1+vLength f.1) : e=f := by
  fin_cases j
  · simp [vDigits] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · rfl
    · simp [vLength] at hte htf
      linarith
    · simp [vLength] at hte htf
      linarith
    · rfl
  · simp [vDigits] at he hf
    exact he.trans hf.symm

inductive VPath (m : Fin 2) : ℕ → Fin 2 → ℝ → ℝ → Prop
  | root : VPath m 0 m 0 0
  | next {n j y h e} : VPath m n j y h → e ∈ vDigits j →
      VPath m (n+1) e.1 (beta*y+e.2.1) (alpha*h+(e.2.2:ℝ))

theorem VPath.intervals {m j k : Fin 2} {n : ℕ} {y h z g t : ℝ}
    (p : VPath m n j y h) (q : VPath m n k z g)
    (hp : y ≤ t ∧ t < y+vLength j)
    (hq : z ≤ t ∧ t < z+vLength k) : j=k ∧ y=z ∧ h=g := by
  induction p generalizing k z g t with
  | root => cases q; exact ⟨rfl,rfl,rfl⟩
  | @next n j y h e p he ih =>
    cases q with
    | @next _ k z g f q hf =>
      obtain ⟨he0,he1⟩ := v_digit_bounds he
      obtain ⟨hf0,hf1⟩ := v_digit_bounds hf
      have hp' : y ≤ t/beta ∧ t/beta < y+vLength j := by
        constructor
        · apply (le_div_iff₀ beta_pos).2
          nlinarith [hp.1]
        · apply (div_lt_iff₀ beta_pos).2
          nlinarith [hp.2]
      have hq' : z ≤ t/beta ∧ t/beta < z+vLength k := by
        constructor
        · apply (le_div_iff₀ beta_pos).2
          nlinarith [hq.1]
        · apply (div_lt_iff₀ beta_pos).2
          nlinarith [hq.2]
      obtain ⟨rfl,rfl,rfl⟩ := ih q hp' hq'
      have ef : e=f := v_digit_unique he hf
        (t := t-beta*y) ⟨by linarith [hp.1],by linarith [hp.2]⟩
        ⟨by linarith [hq.1],by linarith [hq.2]⟩
      subst f
      exact ⟨rfl,rfl,rfl⟩

theorem VPath.same_height {m j k : Fin 2} {n : ℕ} {y h g : ℝ}
    (p : VPath m n j y h) (q : VPath m n k y g) : h=g := by
  exact (p.intervals q ⟨le_rfl,by linarith [vLength_pos j]⟩
    ⟨le_rfl,by linarith [vLength_pos k]⟩).2.2

theorem path_row {K : Label → Set P} {m i : Label} {n : ℕ} {x : P}
    (p : Path (rule K) m n i x) :
    ∃ (z : QR) (h : ℝ), VPath m.2 n i.2 x.im h ∧ x.re=2*eval alpha z+h := by
  induction p with
  | root => exact ⟨0,0,.root,by simp⟩
  | @next n i x e p he ih =>
    obtain ⟨z,h,hv,hx⟩ := ih
    obtain ⟨he',hh,ve,hve,rfl⟩ := mem_digits.mp he
    refine ⟨step 2 z+he'.2,alpha*h+(ve.2.2:ℝ),?_,?_⟩
    · exact hv.next hve
    · simp only [child_re,digitMap,point_re,eval_add,
        eval_step 2 alpha (by simpa using alpha_sq),hx]
      ring

/-- Every depth and every actual child path is quantified. -/
theorem path_anchors_ne {K : Label → Set P} {m i j : Label} {n : ℕ} {x y : P}
    (p : Path (rule K) m n i x) (q : Path (rule K) m n j y) :
    inflate (rule K) n (point 1 0)+y ≠ x := by
  intro hxy
  obtain ⟨z,h,hp,hx⟩ := path_row p
  obtain ⟨w,g,hq,hy⟩ := path_row q
  have him : x.im=y.im := by
    have ht := congrArg Complex.im hxy
    simpa [inflate_im] using ht.symm
  have hh : h=g := by
    rw [him] at hp
    exact hp.same_height hq
  have hre := congrArg Complex.re hxy
  simp only [Complex.add_re,inflate_re,point_re,mul_one] at hre
  apply alpha_pow_not_two_eval n (z-w)
  rw [eval_sub]
  linarith

#print axioms path_anchors_ne
end Aperiodic76.Concrete
