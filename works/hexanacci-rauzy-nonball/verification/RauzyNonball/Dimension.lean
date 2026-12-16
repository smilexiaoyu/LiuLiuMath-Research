import RauzyNonball.Model

/-! The faithful projected model has exactly the advertised real dimension. -/

noncomputable section
open scoped BigOperators

namespace RauzyNonball

def planeTailEquiv (p : ℕ) : Plane (p+1) ≃ₗ[ℝ] (Fin p → ℝ) where
  toFun x := Fin.tail x.val
  invFun y := ⟨Fin.cons (-(∑ i, y i)) y, by
    change ∑ i, Fin.cons (-(∑ j, y j)) y i = 0
    rw [Fin.sum_univ_succ]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hs := plane_sum x
      rw [Fin.sum_univ_succ] at hs
      change -(∑ j : Fin p, x.val j.succ) = x.val 0
      linarith
    · rfl
  right_inv y := by funext i; rfl
  map_add' x y := by funext i; rfl
  map_smul' r x := by funext i; rfl

theorem plane_finrank_succ (p : ℕ) :
    Module.finrank ℝ (Plane (p+1)) = p := by
  calc
    Module.finrank ℝ (Plane (p+1)) = Module.finrank ℝ (Fin p → ℝ) :=
      (planeTailEquiv p).finrank_eq
    _ = p := by simp

theorem plane_finrank (n : ℕ) (hn : 0 < n) :
    Module.finrank ℝ (Plane n) = n - 1 := by
  cases n with
  | zero => omega
  | succ p => simpa using plane_finrank_succ p

end RauzyNonball

#print axioms RauzyNonball.planeTailEquiv
#print axioms RauzyNonball.plane_finrank
