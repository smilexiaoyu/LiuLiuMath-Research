import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Degree one via circle-valued maps

For every space, the exponential quotient identifies precisely the homotopic
maps. Rationalization is an ordinary tensor product over the integers.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
open unitInterval
open scoped TensorProduct nonZeroDivisors

abbrev Circle := AddCircle (1 : ℝ)

lemma circle_cont : Continuous (fun t : ℝ => (t : Circle)) :=
  AddCircle.continuous_mk' 1

lemma circle_int (n : ℤ) : ((n : ℝ) : Circle) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by simp⟩

variable (X : Type*) [TopologicalSpace X]

/-- Exponentiation in additive notation, pointwise reduction mod one. -/
def exponential : C(X, ℝ) →ₗ[ℤ] C(X, Circle) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun f => ⟨fun x => (f x : Circle), circle_cont.comp f.continuous⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

abbrev IntegralH1 := C(X, Circle) ⧸ (exponential X).range

abbrev H1 := ℚ ⊗[ℤ] IntegralH1 X

def classMap : C(X, Circle) →ₗ[ℤ] IntegralH1 X := (exponential X).range.mkQ

def rationalize : IntegralH1 X →ₗ[ℤ] H1 X := TensorProduct.mk ℤ ℚ _ 1

variable {X}

theorem class_zero_iff (f : C(X, Circle)) :
    classMap X f = 0 ↔ ∃ u : C(X, ℝ), ∀ x, (u x : Circle) = f x := by
  rw [classMap, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨u,h⟩ => ⟨u,fun x => DFunLike.congr_fun h x⟩,
    fun ⟨u,h⟩ => ⟨u,ContinuousMap.ext h⟩⟩

/-- The equivalence relation is exactly ordinary unbased homotopy. -/
theorem class_eq_iff_homotopic (f g : C(X, Circle)) :
    classMap X f = classMap X g ↔ ContinuousMap.Homotopic f g := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, class_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨{ toFun := fun p => f p.2 + ((p.1.val * u p.2 : ℝ) : Circle)
              continuous_toFun := (f.continuous.comp continuous_snd).add
                (circle_cont.comp ((continuous_subtype_val.comp continuous_fst).mul
                  (u.continuous.comp continuous_snd)))
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      simp
    · intro x
      change f x + ((1 * u x : ℝ) : Circle) = g x
      rw [one_mul, hu, ContinuousMap.sub_apply, add_sub_cancel]
  · rintro ⟨F⟩
    let G : C(I × X, Circle) :=
      ⟨fun p => F p - f p.2, (map_continuous F).sub (f.continuous.comp continuous_snd)⟩
    have h₀ : ∀ x, G (0,x) = ((0 : C(X,ℝ)) x : Circle) := by
      intro x
      change F (0,x) - f x = 0
      rw [F.apply_zero, sub_self]
    have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
    let U := cov.liftHomotopy G 0 h₀
    refine ⟨⟨fun x => U (1,x), U.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
    intro x
    have h := congrFun (cov.liftHomotopy_lifts G 0 h₀) (1,x)
    change (U (1,x) : Circle) = F (1,x) - f x at h
    rw [F.apply_one] at h
    exact h

theorem rationalize_eq_zero (a : IntegralH1 X) :
    rationalize X a = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • a = 0 := by
  refine (IsLocalizedModule.eq_zero_iff ℤ⁰ (TensorProduct.mk ℤ ℚ (IntegralH1 X) 1)
    (m := a)).trans ?_
  exact ⟨fun ⟨n,h⟩ => ⟨n.val, mem_nonZeroDivisors_iff_ne_zero.mp n.property, h⟩,
    fun ⟨n,hn,h⟩ => ⟨⟨n,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,h⟩⟩

end LiuLiuMath.CRC.Suspension
