import RauzyN4.ColouredSubtiles
import RauzyN4.Inverse
import RauzyN4.OriginalBallSide

/-!
Literal coordinate transport for the original coloured Rauzy subtiles.
This file proves only the exact normalization bridge. It does not assert
that any coloured tile is a ball or supply a macro-cell limit.
-/
noncomputable section
open Set Metric Topology

namespace RauzyN4.BingExactColouredTileTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem total_sub (x y : R4) : total (x - y) = total x - total y := by
  simp only [total, Pi.sub_apply]
  ring

private theorem addDigit_mem (x : stablePlane) : v + x.val ∈ stablePlane := by
  change total (v + x.val) = 0
  rw [total_add, show total v = 0 from total_P e0, x.property, add_zero]

private theorem subDigit_mem (x : stablePlane) : x.val - v ∈ stablePlane := by
  change total (x.val - v) = 0
  rw [total_sub, x.property, show total v = 0 from total_P e0, sub_self]

/-- Translation by the literal first digit vector, on the literal stable plane. -/
def addDigit : stablePlane ≃ₜ stablePlane where
  toFun x := ⟨v + x.val, addDigit_mem x⟩
  invFun x := ⟨x.val - v, subDigit_mem x⟩
  left_inv x := by
    apply Subtype.ext
    change v + x.val - v = x.val
    abel
  right_inv x := by
    apply Subtype.ext
    change v + (x.val - v) = x.val
    abel
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk addDigit_mem
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk subDigit_mem

/-- The original return map, now as an actual ambient homeomorphism of its plane. -/
noncomputable def returnPlaneHomeomorph : ℕ → stablePlane ≃ₜ stablePlane
  | 0 => stableAction
  | n + 1 => ((returnPlaneHomeomorph n).trans stableAction).trans addDigit

theorem returnPlaneHomeomorph_apply (n : ℕ) (x : stablePlane) :
    (returnPlaneHomeomorph n x).val = Coloured.returnMap n x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [returnPlaneHomeomorph, Coloured.returnMap]
    change v + H ((returnPlaneHomeomorph n x).val) =
      v + H (Coloured.returnMap n x.val)
    exact congrArg (fun z : R4 => v + H z) ih

theorem original_image (i : Coloured.Colour) :
    (Subtype.val : stablePlane → R4) ''
        (returnPlaneHomeomorph i.val '' planeTranslate 0) = Coloured.tile i := by
  calc
    (Subtype.val : stablePlane → R4) ''
        (returnPlaneHomeomorph i.val '' planeTranslate 0) =
        Coloured.returnMap i.val ''
          ((Subtype.val : stablePlane → R4) '' planeTranslate 0) := by
      rw [image_image, image_image]
      congr 1
      funext x
      exact returnPlaneHomeomorph_apply i.val x
    _ = Coloured.tile i := by
      rw [OriginalBallSide.plane_original_image]
      rfl

/-- Every literal colour is homeomorphic to the whole literal original tile. -/
def originalTileHomeomorph (i : Coloured.Colour) :
    originalTile ≃ₜ Coloured.tile i :=
  ((OriginalBallSide.planeTileOriginalHomeomorph.symm.trans
      ((returnPlaneHomeomorph i.val).image (planeTranslate 0))).trans
    ((show IsEmbedding (Subtype.val : stablePlane → R4) from
      IsEmbedding.subtypeVal).homeomorphImage
        (returnPlaneHomeomorph i.val '' planeTranslate 0))).trans
    (Homeomorph.setCongr (original_image i))

theorem originalTileHomeomorph_apply (i : Coloured.Colour) (x : originalTile) :
    (originalTileHomeomorph i x).val = Coloured.returnMap i.val x.val := by
  let p : planeTranslate 0 := OriginalBallSide.planeTileOriginalHomeomorph.symm x
  have hp : p.val.val = x.val :=
    (OriginalBallSide.planeTileOriginalHomeomorph_original_point p).symm.trans
      (congrArg Subtype.val
        (OriginalBallSide.planeTileOriginalHomeomorph.apply_symm_apply x))
  change (returnPlaneHomeomorph i.val p.val).val = Coloured.returnMap i.val x.val
  rw [returnPlaneHomeomorph_apply, hp]

def colourThreeOffset : R4 := v + H v + H (H v)

def colourThreeInverse (x : R4) : R4 := G (G (G (G (x - colourThreeOffset))))

theorem returnMap_three (x : R4) :
    Coloured.returnMap 3 x = colourThreeOffset + H (H (H (H x))) := by
  simp only [Coloured.returnMap, colourThreeOffset, H_add]
  abel

theorem colourThreeInverse_returnMap {x : R4} (hx : x ∈ stablePlane) :
    colourThreeInverse (Coloured.returnMap 3 x) = x := by
  have he : Coloured.returnMap 3 x - colourThreeOffset = H (H (H (H x))) := by
    rw [returnMap_three]
    abel
  change G (G (G (G (Coloured.returnMap 3 x - colourThreeOffset)))) = x
  rw [he, G_H, P_eq_self (H_mem_plane _),
    G_H, P_eq_self (H_mem_plane _), G_H, P_eq_self (H_mem_plane _),
    G_H, P_eq_self hx]

theorem colourThreeHomeomorph_symm_apply (x : Coloured.tile (3 : Coloured.Colour)) :
    ((originalTileHomeomorph 3).symm x).val = colourThreeInverse x.val := by
  let y : originalTile := (originalTileHomeomorph 3).symm x
  have hy : Coloured.returnMap 3 y.val = x.val :=
    (originalTileHomeomorph_apply 3 y).symm.trans
      (congrArg Subtype.val ((originalTileHomeomorph 3).apply_symm_apply x))
  change y.val = colourThreeInverse x.val
  rw [← hy, colourThreeInverse_returnMap (originalTile_subset_plane y.property)]

/-- This endpoint is exactly Goals.ClosedThreeBall, with no ambient extension premise. -/
theorem closed_three_ball_of_colour (i : Coloured.Colour)
    (h : Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Coloured.tile i)) :
    Goals.ClosedThreeBall := by
  obtain ⟨h⟩ := h
  exact ⟨h.trans (originalTileHomeomorph i).symm⟩

end RauzyN4.BingExactColouredTileTransport
