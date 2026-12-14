import LiuLiuMath.CRC.SuspensionLocals
import LiuLiuMath.CRC.SuspensionSeam

/-!
# The rational cohomology bridge for the substitution shift

The circle construction is localized at nonzero integers. Neither a uniform
denominator nor a finite window for a potential is an extra hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
open scoped nonZeroDivisors
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {σ : A → List A} (r : Roof (Subshift σ))

abbrev MappingTorus {A : Type*} [TopologicalSpace A] {σ : A → List A}
    (s : Roof (Subshift σ)) := Space (symbolic σ).shift s

/-- Rationalizing the map given on each fibre by t ↦ t w(x) mod 1. -/
def weightClass : (symbolic σ).locals →ₗ[ℚ] H1 (MappingTorus r) :=
  (IsLocalizedModule.map ℤ⁰ (integralLocal σ)
    (TensorProduct.mk ℤ ℚ (IntegralH1 (MappingTorus r)) 1)
    (windClass (symbolic σ).shift r)).toAddMonoidHom.toRatLinearMap

theorem weightClass_integral (w : C(Subshift σ, ℤ)) :
    weightClass r (integralLocal σ w) =
      rationalize _ (windClass (symbolic σ).shift r w) :=
  IsLocalizedModule.map_apply ℤ⁰ (integralLocal σ)
    (TensorProduct.mk ℤ ℚ (IntegralH1 (MappingTorus r)) 1)
    (windClass (symbolic σ).shift r) w

lemma integral_difference {w : C(Subshift σ, ℤ)}
    (h : windClass (symbolic σ).shift r w = 0) :
    integralLocal σ w ∈ (symbolic σ).differences := by
  obtain ⟨u,hu⟩ := (windClass_zero_iff _ _ _).mp h
  refine ⟨integralLocal σ u,fun x => ?_⟩
  rw [integralLocal_apply,hu,Int.cast_sub,integralLocal_apply,integralLocal_apply]

theorem difference_of_zero {f : (symbolic σ).locals} (h : weightClass r f = 0) :
    f ∈ (symbolic σ).differences := by
  obtain ⟨n,w,hw⟩ := clear_denominators f
  have hz : rationalize _ (windClass (symbolic σ).shift r w) = 0 := by
    rw [← weightClass_integral, ← hw, map_zsmul, h, smul_zero]
  obtain ⟨m,hm,hmw⟩ := (rationalize_eq_zero _).mp hz
  have h' : windClass (symbolic σ).shift r (m • w) = 0 := by rw [map_zsmul, hmw]
  have hd := integral_difference r h'
  rw [map_zsmul, ← hw, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hd
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp n.property
  exact ((symbolic σ).differences.smul_mem_iff (Int.cast_ne_zero.mpr hn)).mp
    (((symbolic σ).differences.smul_mem_iff (Int.cast_ne_zero.mpr hm)).mp hd)

theorem zero_of_difference {f : (symbolic σ).locals} (h : f ∈ (symbolic σ).differences) :
    weightClass r f = 0 := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨n,u,hu⟩ := clear_denominators g
  let v : C(Subshift σ, ℤ) := u.comp ⟨(symbolic σ).shift,continuous_shift σ⟩ - u
  have hv (x : Subshift σ) : v x = u ((symbolic σ).shift x) - u x := rfl
  have he : n.val • f = integralLocal σ v := by
    have hp (x : Subshift σ) : n.val • g.val x = (u x : ℚ) :=
      congrFun (congrArg Subtype.val hu) x
    apply Subtype.ext
    funext x
    change n.val • f.val x = (v x : ℚ)
    rw [hg,smul_sub,hp,hp,hv,Int.cast_sub]
  have hz : windClass (symbolic σ).shift r v = 0 :=
    (windClass_zero_iff _ _ _).mpr ⟨u,hv⟩
  have hd : (n.val : ℚ) • weightClass r f = 0 := by
    rw [Int.cast_smul_eq_zsmul ℚ n.val (weightClass r f), ← map_zsmul, he,
      weightClass_integral, hz, map_zero]
  exact (smul_eq_zero.mp hd).resolve_left
    (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp n.property))

theorem ker_weightClass : (weightClass r).ker = (symbolic σ).differences :=
  le_antisymm (fun _ h => difference_of_zero r h) (fun _ h => zero_of_difference r h)

/-- An actual linear map on the repository's rational shift quotient. -/
def inclusion : (symbolic σ).Coinvariants →ₗ[ℚ] H1 (MappingTorus r) :=
  (symbolic σ).differences.liftQ (weightClass r) (ker_weightClass r).ge

theorem inclusion_mk (f : (symbolic σ).locals) :
    inclusion r ((symbolic σ).differences.mkQ f) = weightClass r f := rfl

theorem inclusion_injective : Function.Injective (inclusion r) :=
  LinearMap.ker_eq_bot.mp ((symbolic σ).differences.ker_liftQ_eq_bot
    (weightClass r) _ (ker_weightClass r).le)

theorem finite_coinvariants [Module.Finite ℚ (H1 (MappingTorus r))] :
    Module.Finite ℚ (symbolic σ).Coinvariants :=
  Module.Finite.of_injective (inclusion r) (inclusion_injective r)

theorem finrank_le [Module.Finite ℚ (H1 (MappingTorus r))] :
    Module.finrank ℚ (symbolic σ).Coinvariants ≤ Module.finrank ℚ (H1 (MappingTorus r)) :=
  LinearMap.finrank_le_finrank_of_injective (inclusion_injective r)

end LiuLiuMath.CRC.Suspension
