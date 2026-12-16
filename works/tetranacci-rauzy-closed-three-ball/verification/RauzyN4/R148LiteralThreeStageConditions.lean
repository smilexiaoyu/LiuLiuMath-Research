import RauzyN4.R148LiteralPhysicalStageTerminal
import RauzyN4.R148PhysicalExteriorCells

/-! Three geometric conditions on the original stage pullbacks imply the
original goal. The exterior incidence is derived from literal ancestry. -/

noncomputable section
open Set Filter Metric Topology

namespace RauzyN4.R148LiteralThreeStageConditions

open R148NormalizedMacroRecursion R148PhysicalNormalizedLimits R148PhysicalAmbientModelCells
open BingPhysicalColouredTileTransport R148ColourThreeSourceChart R148LiteralPhysicalStageTerminal
open R148PhysicalExteriorCells

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem actual_frozen_exterior
    (f : ℕ → E3 ≃ₜ E3) (initial : ∀ x, f 0 x = x)
    (depth : ℕ → ℕ) (zero : depth 0 = 0)
    (coherent : ∀ a (s : ValidAddress) n, a ≤ n →
      f n '' modelCell f depth a s = physicalNormalized s.val (depth n-depth a+3) (depth a)) :
    ∀ a y, y ∈ frontier sourceSolid → ∃ t : ValidAddress,
      y ∈ modelCell f depth a t ∧ modelCell f depth a t ∩ sourceSolid ⊆ frontier sourceSolid := by
  intro a
  have hroot : f a '' sourceSolid = physicalNormalized colourThree.val (depth a+3) 0 := by
    simpa only [initial_cell f depth initial zero,zero,Nat.sub_zero] using coherent 0 colourThree a (Nat.zero_le a)
  exact exterior_of_root_image (f a) colourThree sourceSolid (depth a) hroot

/-- The source, every address, each current solid and the normalization at
both levels are fixed by the original seven-edge rule. The hypothesized
stage correspondence, shrinking whole-pair faces and protected interior
cells are the three remaining geometric properties of the ambient stages. -/
theorem original_closed_three_ball_of_three_stage_conditions
    (f : ℕ → E3 ≃ₜ E3) (initial : ∀ x, f 0 x = x)
    (depth : ℕ → ℕ) (zero : depth 0 = 0) (cofinal : Tendsto depth atTop atTop)
    (coherent : ∀ a (s : ValidAddress) n, a ≤ n →
      f n '' modelCell f depth a s = physicalNormalized s.val (depth n-depth a+3) (depth a))
    (mesh : ℕ → ℝ) (shrinks : Tendsto mesh atTop (𝓝 0))
    (faces : ∀ a x, x ∈ frontier sourceSolid → ∃ s t : ValidAddress,
      x ∈ modelCell f depth a s ∩ modelCell f depth a t ∧
      ∀ u ∈ modelCell f depth a s ∩ modelCell f depth a t,
        ∀ v ∈ modelCell f depth a s ∩ modelCell f depth a t, dist u v ≤ mesh a)
    (protection : ∀ x ∈ interior sourceSolid, ∃ (a : ℕ) (s : ValidAddress),
      x ∈ modelCell f depth a s ∧ modelCell f depth a s ⊆ interior sourceSolid) :
    Goals.ClosedThreeBall :=
  original_closed_three_ball_of_literal_stages f initial depth zero cofinal coherent mesh shrinks faces
    protection (actual_frozen_exterior f initial depth zero coherent)

end RauzyN4.R148LiteralThreeStageConditions
