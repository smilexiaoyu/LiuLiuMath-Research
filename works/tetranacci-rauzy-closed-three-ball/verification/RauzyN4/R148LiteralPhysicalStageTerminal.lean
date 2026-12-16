import RauzyN4.R148ColourThreeSourceConjugate
import RauzyN4.R148PhysicalStageLimits
import RauzyN4.R148PhysicalContactReflection
import RauzyN4.R148PhysicalAmbientModelCells

/-!
Endpoint for a literal global blocked realization. The sets in all four
geometric hypotheses are defined as pullbacks of the actual normalized
macro-three bodies. No limit map, separate family of cells, contact
reflection, openness or convergence witness is supplied as an input.
-/

noncomputable section
open Set Metric Filter Topology

namespace RauzyN4.R148LiteralPhysicalStageTerminal

open BingPhysicalColouredTileTransport R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148NormalizedMacroRecursion R148PhysicalNormalizedLimits R148PhysicalAmbientModelCells
open R148ColourThreeSourceChart R148ColourThreeSourceConjugate R148PhysicalStageLimits
open R148PhysicalContactReflection BingMeshContactLimit LocalizedTerminal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def colourThree : ValidAddress := ⟨(0,3),valid_zero 3⟩

theorem initial_cell (f : ℕ → E3 ≃ₜ E3) (depth : ℕ → ℕ)
    (initial : ∀ x, f 0 x = x) (zero : depth 0 = 0) :
    modelCell f depth 0 colourThree = sourceSolid := by
  ext x
  change f 0 x ∈ BingPhysicalColouredTileTransport.toEuclidean '' ((H^[depth 0]) ''
    ((H^[3]) '' (P '' macroCarrier (0,3) 3))) ↔ x ∈ sourceSolid
  rw [initial,zero]
  change x ∈ BingPhysicalColouredTileTransport.toEuclidean '' (id '' ((H^[3]) '' (P '' macroCarrier (0,3) 3))) ↔ x ∈ sourceSolid
  rw [Set.image_id] <;> rfl

/-- The remaining inputs concern the geometric realization and its actual
whole pair faces, protected cells and exterior incidences. All quantities
in the conclusion refer to the unchanged original goal. -/
theorem original_closed_three_ball_of_literal_stages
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
      x ∈ modelCell f depth a s ∧ modelCell f depth a s ⊆ interior sourceSolid)
    (exterior : ∀ a y, y ∈ frontier sourceSolid → ∃ t : ValidAddress,
      y ∈ modelCell f depth a t ∧ modelCell f depth a t ∩ sourceSolid ⊆ frontier sourceSolid) :
    Goals.ClosedThreeBall := by
  let F := ambientLimit f
  have capture (a : ℕ) (x : E3) : ∃ s : MacroAddress, ∀ n ≥ a, ∃ d : ℕ,
      f n x ∈ physicalNormalized s d (depth a) := by
    obtain ⟨s,hx⟩ := modelCell_cover f depth a x
    exact ⟨s.val,fun n hn => ⟨_,(coherent a s n hn).subset ⟨x,hx,rfl⟩⟩⟩
  obtain ⟨unif,move⟩ := physical_stages_converge f initial depth cofinal capture
  have cont : Continuous F :=
    unif.continuous (Eventually.of_forall (fun n => (f n).continuous)).frequently
  have images (a : ℕ) (s : ValidAddress) : F '' modelCell f depth a s = physicalTarget s.val (depth a) := by
    let d (n : ℕ) := depth n-depth a+3
    have hd : Tendsto d atTop atTop := by
      apply Filter.tendsto_atTop.mpr
      intro k
      filter_upwards [cofinal.eventually (eventually_ge_atTop (k+depth a))] with n hn
      dsimp [d]
      omega
    apply physical_closed_cell_image _ (modelCell_compact f depth a s) s.val (depth a)
      (fun n x => f n x) F cont unif d hd
    exact (eventually_ge_atTop a).mono (fun n hn => coherent a s n hn)
  have maps (a : ℕ) (s : ValidAddress) :
      MapsTo F (modelCell f depth a s) (physicalTarget s.val (depth a)) :=
    fun x hx => (images a s).subset ⟨x,hx,rfl⟩
  have four (a : ℕ) (r : Fin 4 → ValidAddress) (y : E3)
      (hy : ∀ k, y ∈ physicalTarget (r k).val (depth a)) :
      ∃ z, ∀ k, z ∈ modelCell f depth a (r k) :=
    four_in_stage_cells (f a) (fun k => modelCell f depth a (r k)) (fun k => (r k).val)
      (fun k => (r k).property) (depth a) (fun k => modelCell_image f depth a (r k)) y hy
  have pair (a : ℕ) (s t : ValidAddress) (y : E3)
      (ys : y ∈ physicalTarget s.val (depth a)) (yt : y ∈ physicalTarget t.val (depth a)) :
      (modelCell f depth a s ∩ modelCell f depth a t).Nonempty := by
    let r : Fin 4 → ValidAddress := ![s,t,s,t]
    obtain ⟨z,hz⟩ := four a r y (by
      intro k
      fin_cases k
      · exact ys
      · exact yt
      · exact ys
      · exact yt)
    exact ⟨z,hz 0,hz 1⟩
  have inj := boundary_injective_of_whole_pair_faces sourceSolid F (fun _ => ValidAddress)
    (modelCell f depth) (fun a s => physicalTarget s.val (depth a)) maps four mesh shrinks faces
  have sep := separated_images_of_protected_cells sourceSolid F (fun _ => ValidAddress)
    (modelCell f depth) (fun a s => physicalTarget s.val (depth a)) maps pair protection exterior
  have image : F '' sourceSolid = BingPhysicalColouredTileTransport.toEuclidean '' Coloured.tile 3 := by
    rw [← initial_cell f depth initial zero,images,zero]
    exact physicalTarget_zero_root 3
  exact closed_three_ball_of_colour_three_limit f F unif move image sep inj

end RauzyN4.R148LiteralPhysicalStageTerminal
