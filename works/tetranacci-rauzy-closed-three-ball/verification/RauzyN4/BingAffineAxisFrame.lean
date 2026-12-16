import RauzyN4.BingTransverseCube
import RauzyN4.BingTransversePrismPair
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

noncomputable section
namespace RauzyN4.BingAffineAxisFrame

open BingTransverseCube (E Space coords)
open BingTransversePrismPair (mark)

set_option autoImplicit false
set_option Elab.async false

private theorem move_nonzero {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : E ≃ₗ[ℝ] E, g v = w := by
  let A := LinearEquiv.toSpanNonzeroSingleton ℝ E v hv
  let B := LinearEquiv.toSpanNonzeroSingleton ℝ E w hw
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (A.symm.trans B)
  have ha : (A 1 : E) = v := one_smul ℝ v
  have hb : (B 1 : E) = w := one_smul ℝ w
  refine ⟨g, ?_⟩
  calc
    g v = g (A 1 : E) := congrArg g ha.symm
    _ = (B (A.symm (A 1)) : E) := (hg (A 1)).symm
    _ = w := by rw [A.symm_apply_apply]; exact hb

/-- Parametrize the line through two distinct physical points by the marked
vertical axis. The unit axial vector is sent to their exact difference. -/
theorem exists_axis_frame {x y : E} (hne : x ≠ y) :
    ∃ Q : Space ≃ᵃ[ℝ] E, Q (mark 1) = x ∧ Q (mark 2) = y ∧
      Q.linear (mark 1) = y - x ∧
      ∀ t : ℝ, Q (mark t) = AffineMap.lineMap x y (t - 1) := by
  have hmark : mark 1 ≠ 0 := by
    intro h
    have h' := congrArg (fun z : Space => z.2) h
    exact one_ne_zero (show (1 : ℝ) = 0 from h')
  have hv : coords (mark 1) ≠ 0 := fun h => hmark (coords.injective (h.trans coords.map_zero.symm))
  obtain ⟨g, hg⟩ := move_nonzero hv (sub_ne_zero.mpr hne.symm)
  let L := coords.toLinearEquiv.trans g
  have hL : L (mark 1) = y - x := hg
  let Q := (AffineEquiv.vaddConst ℝ (mark 1)).symm.trans
    (L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ x))
  have along (t : ℝ) : Q (mark t) = AffineMap.lineMap x y (t - 1) := by
    have hm : mark t - mark 1 = (t - 1) • mark 1 := by
      apply Prod.ext
      · apply Prod.ext <;> change (0 : ℝ) - 0 = (t - 1) * 0 <;> simp
      · change t - 1 = (t - 1) * 1
        simp
    change L (mark t - mark 1) + x = _
    rw [hm, map_smul, hL, AffineMap.lineMap_apply_module']
  exact ⟨Q, by simpa only [sub_self, AffineMap.lineMap_apply_zero] using along 1,
    by simpa only [show (2 : ℝ) - 1 = 1 by norm_num, AffineMap.lineMap_apply_one] using along 2,
    hL, along⟩

end RauzyN4.BingAffineAxisFrame
