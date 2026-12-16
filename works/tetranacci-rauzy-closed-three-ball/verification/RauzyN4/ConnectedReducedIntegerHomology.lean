import RauzyN4.SingularRelativeLowDegrees
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! The actual reduced H0 augmentation vanishes on a path-connected space.
The only algebraic bridge is injectivity of a surjective Z-endomorphism. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace RauzyN4.IntegerHomology
set_option maxHeartbeats 2000000

theorem integer_epi_mono (f : coefficients ⟶ coefficients) [Epi f] : Mono f := by
  have hf (z : ℤ) : f z = z * f 1 := by
    simpa only [smul_eq_mul,mul_one] using f.hom.map_smul z (1 : ℤ)
  obtain ⟨k,hk⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance (1 : ℤ)
  have hn : f 1 ≠ 0 := by
    intro he
    rw [hf k,he,mul_zero] at hk
    exact zero_ne_one hk
  apply (ModuleCat.mono_iff_injective f).mpr
  intro a b hab
  rw [hf a,hf b] at hab
  exact mul_right_cancel₀ hn hab

/-- This concerns the actual terminal-map augmentation, not just an
abstract isomorphism of its source with the integers. -/
theorem pointAugmentation_isIso_of_pathConnected (X : TopCat.{0}) [PathConnectedSpace X] :
    IsIso (pointAugmentation X) := by
  let e := zeroIso X
  let f : coefficients ⟶ coefficients := e.inv ≫ pointAugmentation X
  haveI : Epi f := by dsimp only [f]; infer_instance
  haveI : Mono f := integer_epi_mono f
  haveI : IsIso f := isIso_of_mono_of_epi f
  have he : pointAugmentation X = e.hom ≫ f := by simp [f]
  rw [he]
  infer_instance

theorem reducedZero_isZero_of_pathConnected (X : TopCat.{0}) [PathConnectedSpace X] :
    IsZero (reducedZero X) := by
  haveI := pointAugmentation_isIso_of_pathConnected X
  exact isZero_kernel_of_mono (pointAugmentation X)

end RauzyN4.IntegerHomology
