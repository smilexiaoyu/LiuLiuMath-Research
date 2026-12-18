import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

namespace RationalBase

/-- A finite rational killed transition operator whose D-step sup norm
contracts strictly has a genuine rational resolvent. This proof avoids
introducing any axioms about matrix inverses or infinite tails. -/
theorem rational_resolvent_of_killed_contraction {S : Type*} [Fintype S] [Nonempty S]
    (P : Module.End ℚ (S→ℚ)) (D : Nat) (α : ℚ) (hα : α<1)
    (h : ∀ (f : S→ℚ) (M : ℚ), (∀ i, |f i|≤M) → ∀ i, |((P^D) f) i|≤α*M) :
    Function.Bijective ((1-P : Module.End ℚ (S→ℚ))) := by
  classical
  have kernel (f : S→ℚ) (hf : ((1-P : Module.End ℚ (S→ℚ)) f)=0) : f=0 := by
    have eq : P f=f := by
      change f-P f=0 at hf
      exact (sub_eq_zero.mp hf).symm
    have eq' (n : Nat) : (P^n) f=f := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ]
        change (P^n) (P f)=f
        rw [eq,ih]
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset S) (fun i=>|f i|)
      Finset.univ_nonempty
    have hmax : ∀ i,|f i|≤|f j| := fun i => hj i (Finset.mem_univ i)
    have hc := h f |f j| hmax j
    rw [eq'] at hc
    have hj0 : |f j|≤0 := by
      by_contra! hpos
      have hlt := mul_lt_mul_of_pos_right hα hpos
      rw [one_mul] at hlt
      exact (not_lt_of_ge hc) hlt
    funext i
    exact abs_eq_zero.mp (le_antisymm ((hmax i).trans hj0) (abs_nonneg _))
  have hinj : Function.Injective ((1-P : Module.End ℚ (S→ℚ))) := by
    intro a b hab
    have hh : ((1-P : Module.End ℚ (S→ℚ)) (a-b))=0 := by
      rw [map_sub,hab,sub_self]
    exact sub_eq_zero.mp (kernel _ hh)
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

theorem rational_harmonic_unique {S : Type*} [Fintype S] (P : Module.End ℚ (S→ℚ))
    (h : Function.Bijective (1-P : Module.End ℚ (S→ℚ))) (g : S→ℚ) :
    ∃! f : S→ℚ,f-P f=g := by
  exact h.existsUnique g

#print axioms rational_resolvent_of_killed_contraction
end RationalBase
