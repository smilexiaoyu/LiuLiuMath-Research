import RauzyN4.AmbientSphereSide
import RauzyN4.R148ActualSphereSides
import RauzyN4.Goals

/-! Discharge the final ORIGINAL body-side identification, retaining the
exact infinite-address tile and the SAME ambient boundary homeomorphism.
This does NOT construct the ambient boundary homeomorphism itself. -/
noncomputable section
open Set Topology Metric
namespace RauzyN4.OriginalBallSide
open R148ActualSphereSides
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
abbrev E3:=EuclideanSpace ℝ (Fin 3)

theorem plane_original_image :
    (Subtype.val:stablePlane→R4) '' planeTranslate 0=originalTile := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hy
  · intro hx
    refine ⟨⟨x,originalTile_subset_plane hx⟩,?_,rfl⟩
    simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hx

def planeTileOriginalHomeomorph : ↥(planeTranslate 0)≃ₜ↥originalTile :=
  ((show IsEmbedding (Subtype.val:stablePlane→R4) from IsEmbedding.subtypeVal).homeomorphImage
    (planeTranslate 0)).trans (Homeomorph.setCongr plane_original_image)

theorem planeTileOriginalHomeomorph_original_point (x:↥(planeTranslate 0)) :
    (planeTileOriginalHomeomorph x).val=x.val.val := rfl

def BoundaryStandardization : Prop :=
  ∃h:stablePlane≃ₜE3,h '' frontier (planeTranslate 0)=sphere (0:E3) 1

/-- A missing bounded-side proof is NOT an extra hypothesis. The same
ambient map supplied for the original boundary already sends the original
body to the exact standard closed ball. -/
theorem same_map_original_body (h:stablePlane≃ₜE3)
    (hb:h '' frontier (planeTranslate 0)=sphere (0:E3) 1) :
    h '' planeTranslate 0=closedBall (0:E3) 1 :=
  AmbientSphereSide.same_homeomorph_image_body (planeTranslate 0) originalPlaneTile_isCompact
    (original_interior_nonempty.mono interior_subset) original_regular_closed h 1 (by norm_num) hb.subset

theorem same_map_original_interior (h:stablePlane≃ₜE3)
    (hb:h '' frontier (planeTranslate 0)=sphere (0:E3) 1) :
    h '' interior (planeTranslate 0)=ball (0:E3) 1 :=
  AmbientSphereSide.same_homeomorph_image_interior (planeTranslate 0) originalPlaneTile_isCompact
    (original_interior_nonempty.mono interior_subset) original_regular_closed h 1 (by norm_num) hb.subset

theorem same_map_original_exterior (h:stablePlane≃ₜE3)
    (hb:h '' frontier (planeTranslate 0)=sphere (0:E3) 1) :
    h '' (planeTranslate 0)ᶜ=(closedBall (0:E3) 1)ᶜ :=
  AmbientSphereSide.same_homeomorph_image_complement (planeTranslate 0) originalPlaneTile_isCompact
    (original_interior_nonempty.mono interior_subset) original_regular_closed h 1 (by norm_num) hb.subset

theorem original_body_preimage (h:stablePlane≃ₜE3)
    (hb:h '' frontier (planeTranslate 0)=sphere (0:E3) 1) :
    planeTranslate 0=h ⁻¹' closedBall (0:E3) 1 :=
  AmbientSphereSide.body_preimage_is_exact (planeTranslate 0) originalPlaneTile_isCompact
    (original_interior_nonempty.mono interior_subset) original_regular_closed h 1 (by norm_num) hb.subset

theorem original_infinite_address_membership (h:stablePlane≃ₜE3)
    (hb:h '' frontier (planeTranslate 0)=sphere (0:E3) 1) (x:stablePlane) :
    x.val∈originalTile ↔ ‖h x‖≤1 := by
  change (x∈(Subtype.val:stablePlane→R4) ⁻¹' originalTile) ↔ _
  have hk:(Subtype.val:stablePlane→R4) ⁻¹' originalTile=planeTranslate 0:=by
    ext y;simp only [mem_preimage,planeTranslate,translatedTile_zero,mem_setOf_eq]
  rw [hk,original_body_preimage h hb]
  simp only [mem_preimage,mem_closedBall,dist_zero_right]

/-- This equivalence consumes the original pre-existing Goals.AmbientThreeBall,
not a renamed weaker proxy conclusion. -/
theorem ambient_ball_iff_boundary_standardization :
    Goals.AmbientThreeBall ↔ BoundaryStandardization := by
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨h,?_⟩
    rw [h.image_frontier,hh,frontier_closedBall (0:E3) (by norm_num : (1:ℝ)≠0)]
  · rintro ⟨h,hb⟩
    exact ⟨h,same_map_original_body h hb⟩

def originalBallHomeomorph (h:stablePlane≃ₜE3)
    (hb:h '' frontier (planeTranslate 0)=sphere (0:E3) 1) :
    ↥(closedBall (0:E3) 1)≃ₜ↥originalTile :=
  ((h.image (planeTranslate 0)).trans (Homeomorph.setCongr (same_map_original_body h hb))).symm.trans
    planeTileOriginalHomeomorph

theorem original_closed_ball_goal_of_boundary_standardization
    (hs:BoundaryStandardization) : Goals.ClosedThreeBall := by
  obtain ⟨h,hb⟩:=hs
  exact ⟨originalBallHomeomorph h hb⟩

end RauzyN4.OriginalBallSide
