import RauzyN4.BingExactColouredTileTransport
import RauzyN4.BingEuclideanSupBall
import RauzyN4.R148ActualSphereCompactification

/-! Exact restriction of the original stable-plane coordinate chart to each
literal coloured tile. This is a coordinate bridge, with no approximation,
extension, local-flatness, or boundary-parametrization assumption. -/
noncomputable section
open Set Metric Topology

namespace RauzyN4.BingPhysicalColouredTileTransport

open R148ActualSphereCompactification BingExactColouredTileTransport BingEuclideanSupBall

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev V3 := Fin 3 → ℝ

def toEuclidean (x : R4) : E3 := planeEuclideanHomeomorph ⟨P x, total_P x⟩

theorem colour_subset_plane (i : Coloured.Colour) : Coloured.tile i ⊆ stablePlane :=
  (Coloured.tile_subset i).trans originalTile_subset_plane

def colourOnPlane (i : Coloured.Colour) : Set stablePlane := {x | x.val ∈ Coloured.tile i}

def tilePlaneHomeomorph (i : Coloured.Colour) : Coloured.tile i ≃ₜ colourOnPlane i where
  toFun x := ⟨⟨x.val, colour_subset_plane i x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv x := rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  continuous_toFun :=
    ((continuous_subtype_val : Continuous (fun x : Coloured.tile i => x.val)).subtype_mk
      (fun x => colour_subset_plane i x.property)).subtype_mk (fun x => x.property)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x => x.property)

theorem toEuclidean_on_plane (x : stablePlane) :
    toEuclidean x.val = planeEuclideanHomeomorph x := by
  apply congrArg planeEuclideanHomeomorph
  exact Subtype.ext (P_eq_self x.property)

theorem plane_image_eq (i : Coloured.Colour) :
    planeEuclideanHomeomorph '' colourOnPlane i = toEuclidean '' Coloured.tile i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, toEuclidean_on_plane x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, colour_subset_plane i hx⟩, hx,
      (toEuclidean_on_plane ⟨x, colour_subset_plane i hx⟩).symm⟩

/-- The exact restriction of Q, with the original four-coordinate tile as source. -/
def colourEuclideanHomeomorph (i : Coloured.Colour) :
    Coloured.tile i ≃ₜ (toEuclidean '' Coloured.tile i) :=
  ((tilePlaneHomeomorph i).trans (planeEuclideanHomeomorph.image (colourOnPlane i))).trans
    (Homeomorph.setCongr (plane_image_eq i))

theorem colourEuclideanHomeomorph_apply (i : Coloured.Colour) (x : Coloured.tile i) :
    (colourEuclideanHomeomorph i x).val = toEuclidean x.val := by
  change planeEuclideanHomeomorph ⟨x.val, colour_subset_plane i x.property⟩ = toEuclidean x.val
  exact (toEuclidean_on_plane ⟨x.val, colour_subset_plane i x.property⟩).symm

theorem colourEuclideanHomeomorph_symm_apply (i : Coloured.Colour)
    (y : toEuclidean '' Coloured.tile i) :
    ((colourEuclideanHomeomorph i).symm y).val = (planeEuclideanHomeomorph.symm y.val).val := by
  let x : Coloured.tile i := (colourEuclideanHomeomorph i).symm y
  have he : toEuclidean x.val = y.val :=
    (colourEuclideanHomeomorph_apply i x).symm.trans
      (congrArg Subtype.val ((colourEuclideanHomeomorph i).apply_symm_apply y))
  have hp : planeEuclideanHomeomorph ⟨x.val, colour_subset_plane i x.property⟩ = y.val :=
    (toEuclidean_on_plane ⟨x.val, colour_subset_plane i x.property⟩).symm.trans he
  have hi := congrArg planeEuclideanHomeomorph.symm hp
  rw [planeEuclideanHomeomorph.symm_apply_apply] at hi
  exact congrArg Subtype.val hi

theorem closed_three_ball_of_euclidean_colour (i : Coloured.Colour)
    (h : Nonempty (closedBall (0 : E3) 1 ≃ₜ (toEuclidean '' Coloured.tile i))) :
    Goals.ClosedThreeBall := by
  obtain ⟨h⟩ := h
  exact closed_three_ball_of_colour i ⟨h.trans (colourEuclideanHomeomorph i).symm⟩

theorem closed_three_ball_of_sup_colour (i : Coloured.Colour)
    (h : Nonempty (closedBall (0 : V3) 1 ≃ₜ (toEuclidean '' Coloured.tile i))) :
    Goals.ClosedThreeBall := by
  obtain ⟨h⟩ := h
  exact closed_three_ball_of_euclidean_colour i
    ⟨(euclideanSupClosedBallHomeomorph 3).trans h⟩

/-- An ambient coordinate conjugacy is undone on the target before the literal goal. -/
theorem closed_three_ball_of_conjugated_colour (i : Coloured.Colour) (T : E3 ≃ₜ V3)
    (h : Nonempty (closedBall (0 : V3) 1 ≃ₜ (T '' (toEuclidean '' Coloured.tile i)))) :
    Goals.ClosedThreeBall := by
  obtain ⟨h⟩ := h
  exact closed_three_ball_of_sup_colour i
    ⟨h.trans (T.image (toEuclidean '' Coloured.tile i)).symm⟩

end RauzyN4.BingPhysicalColouredTileTransport
