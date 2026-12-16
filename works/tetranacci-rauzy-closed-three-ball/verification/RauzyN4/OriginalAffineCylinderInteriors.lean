import RauzyN4.OriginalInteriorPaths
import RauzyN4.OriginalBoundaryHomotopySphere

/-! Whole affine cylinders and their genuine relative interiors.
Each full cylinder is a homeomorphic image of the unchanged original tile
inside stablePlane. The actual relative interior is nonempty and path
connected and lies in the original open interior. No claim that an
intersection of two closed cells contains an interior portal is made. -/
noncomputable section
open Set Topology
namespace RauzyN4.AffineCylinderInteriors
set_option autoImplicit false
set_option maxHeartbeats 5000000

def wordHomeomorph : PairWord → stablePlane ≃ₜ stablePlane
  | [] => Homeomorph.refl _
  | a :: w => (wordHomeomorph w).trans (planeDigitHomeomorph a.2)

@[simp] theorem wordHomeomorph_val (w : PairWord) (x : stablePlane) :
    (wordHomeomorph w x : R4) = affineWord w (x : R4) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (if a.2 then (1 : ℝ) else 0) • v + H (wordHomeomorph w x : R4) =
      digitMap a.2 (affineWord w (x : R4))
    rw [ih]
    rfl

theorem wordHomeomorph_image_tile (w : PairWord) :
    wordHomeomorph w '' planeTranslate 0 = planeCylinder w := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hyK : (y : R4) ∈ originalTile := by
      simpa only [planeTranslate,translatedTile_zero,Set.mem_setOf_eq] using hy
    change (wordHomeomorph w y : R4) ∈ affineWord w '' originalTile
    rw [wordHomeomorph_val]
    exact ⟨y,hyK,rfl⟩
  · intro hx
    obtain ⟨y,hy,he⟩ := hx
    let z : stablePlane := ⟨y,originalTile_subset_plane hy⟩
    refine ⟨z,?_,?_⟩
    · simpa only [planeTranslate,translatedTile_zero,Set.mem_setOf_eq] using hy
    · apply Subtype.ext
      rw [wordHomeomorph_val]
      exact he

theorem planeCylinder_interior_eq_image (w : PairWord) :
    interior (planeCylinder w) =
      wordHomeomorph w '' interior (planeTranslate 0) := by
  rw [← wordHomeomorph_image_tile]
  exact ((wordHomeomorph w).image_interior (planeTranslate 0)).symm

theorem planeCylinder_regular_closed (w : PairWord) :
    closure (interior (planeCylinder w)) = planeCylinder w := by
  rw [planeCylinder_interior_eq_image, ← (wordHomeomorph w).image_closure,
    original_regular_closed, wordHomeomorph_image_tile]

theorem planeCylinder_interior_nonempty (w : PairWord) :
    (interior (planeCylinder w)).Nonempty := by
  rw [planeCylinder_interior_eq_image]
  exact original_interior_nonempty.image (wordHomeomorph w)

theorem planeCylinder_interior_isPathConnected (w : PairWord) :
    IsPathConnected (interior (planeCylinder w)) := by
  rw [planeCylinder_interior_eq_image]
  exact original_interior_isPathConnected.image (wordHomeomorph w).continuous

theorem planeCylinder_subset_tile (w : PairWord) :
    planeCylinder w ⊆ planeTranslate 0 := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hx
  have hK : (x : R4) ∈ originalTile := he ▸ affineWord_mem hy w
  simpa only [planeTranslate,translatedTile_zero,Set.mem_setOf_eq] using hK

theorem planeCylinder_interior_subset_original_interior (w : PairWord) :
    interior (planeCylinder w) ⊆ interior (planeTranslate 0) :=
  interior_mono (planeCylinder_subset_tile w)

end RauzyN4.AffineCylinderInteriors
