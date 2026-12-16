import RauzyN4.R148PhysicalNormalizedLimits
import RauzyN4.R148AmbientMacroCover

/-! All valid macro bodies cover the entire physical Euclidean space at
every inner and outer normalization. Hence their preimages give actual
closed source cells without a separate index family or cover hypothesis. -/

noncomputable section
open Set Metric Topology

namespace RauzyN4.R148PhysicalAmbientModelCells

open R148NormalizedMacroRecursion R148SteppedSurfaceProjection R148AmbientMacroCover
open R148PhysicalNormalizedLimits BingPhysicalColouredTileTransport R148ActualSphereCompactification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev ValidAddress := {s : MacroAddress // ValidFacet s.1 s.2}

private theorem scale_onto (n : ℕ) (x : stablePlane) :
    ∃ w : stablePlane, (H^[n]) w.val = x.val := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (stableAction.symm x)
    refine ⟨w,?_⟩
    rw [Function.iterate_succ_apply',hw]
    exact congrArg Subtype.val (stableAction.apply_symm_apply x)

theorem physical_valid_cover (n j : ℕ) (y : E3) :
    ∃ s : ValidAddress, y ∈ physicalNormalized s.val n j := by
  let z := planeEuclideanHomeomorph.symm y
  obtain ⟨b,hb⟩ := scale_onto j z
  obtain ⟨a,ha⟩ := scale_onto n b
  obtain ⟨s,hs⟩ := iUnion_eq_univ_iff.mp (iUnion_body n) a
  obtain ⟨valid,raw⟩ := (mem_body_iff n s a).mp hs
  refine ⟨⟨s,valid⟩,(H^[j]) b.val,⟨b.val,⟨a.val,raw,ha⟩,rfl⟩,?_⟩
  rw [hb]
  exact (toEuclidean_on_plane z).trans (planeEuclideanHomeomorph.apply_symm_apply y)

/-- These are the full closed source cells at a specified frozen stage. -/
def modelCell (f : ℕ → E3 ≃ₜ E3) (depth : ℕ → ℕ) (a : ℕ) (s : ValidAddress) : Set E3 :=
  f a ⁻¹' physicalNormalized s.val 3 (depth a)

theorem modelCell_image (f : ℕ → E3 ≃ₜ E3) (depth : ℕ → ℕ) (a : ℕ) (s : ValidAddress) :
    f a '' modelCell f depth a s = physicalNormalized s.val 3 (depth a) := by
  exact (f a).surjective.image_preimage _

theorem modelCell_compact (f : ℕ → E3 ≃ₜ E3) (depth : ℕ → ℕ) (a : ℕ) (s : ValidAddress) :
    IsCompact (modelCell f depth a s) :=
  (f a).isClosedEmbedding.isCompact_preimage (physicalNormalized_compact s.val 3 (depth a))

theorem modelCell_cover (f : ℕ → E3 ≃ₜ E3) (depth : ℕ → ℕ) (a : ℕ) (x : E3) :
    ∃ s : ValidAddress, x ∈ modelCell f depth a s :=
  physical_valid_cover 3 (depth a) (f a x)

end RauzyN4.R148PhysicalAmbientModelCells
