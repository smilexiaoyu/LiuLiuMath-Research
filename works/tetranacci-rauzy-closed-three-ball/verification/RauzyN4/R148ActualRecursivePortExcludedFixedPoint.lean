import RauzyN4.R148ActualRecursivePortRootIdentifications
import RauzyN4.R148ActualRecursiveOpenPortGeometry

/-!
The actual exit fixed point is absent from all four whole first-level
recursive-port disks.  The two complete affine frames used below have
nonzero A3 lattice points as their exact inverse images.  The original
finite-code exclusion proves that neither inverse image belongs to the
original tile.  Every point and every alias of each disk is retained.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualRecursivePortExcludedFixedPoint
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenPortGeometry

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

private def latticeFramePoint (q : Z4) : stablePlane :=
  ⟨proj q, total_P _⟩

private def a0FrameCoeff : Z4 := ![0, 0, -1, 1]
private def a110FrameCoeff : Z4 := ![-1, 0, 0, 1]

private theorem nonzero_a3_projection_not_mem_tile (q : Z4)
    (hq : IsA3 q) (hne : q ≠ 0) : proj q ∉ originalTile := by
  rintro ⟨d, hd, he⟩
  have hp : proj q = latticeVec q := proj_on_a3 hq
  have heq : originalCode d - originalCode (fun _ => false) = latticeVec q := by
    rw [he, code_zero, sub_zero, hp]
  have hz : TailZero 0 (fun _ => false) := by
    intro n hn
    rfl
  exact hne (finite_address_exclusive hq admissible_zero hd hz heq)

/-- The entire fixed point has this exact inverse image in the a0 frame. -/
theorem fixedPoint_eq_a0_lattice_frame :
    fixedPoint = wordHomeomorph (word a0Blocks) (latticeFramePoint a0FrameCoeff) := by
  apply Subtype.ext
  rw [fixedPoint_val, wordHomeomorph_formula]
  change proj fixedPointCoeff = proj (wordShift (word a0Blocks)) +
    (H^[(word a0Blocks).length]) (proj a0FrameCoeff)
  rw [iterate_proj, ← proj_add]
  congr 1
  decide

/-- The entire fixed point has this exact inverse image in the a110 frame. -/
theorem fixedPoint_eq_a110_lattice_frame :
    fixedPoint = wordHomeomorph (word a110Blocks) (latticeFramePoint a110FrameCoeff) := by
  apply Subtype.ext
  rw [fixedPoint_val, wordHomeomorph_formula]
  change proj fixedPointCoeff = proj (wordShift (word a110Blocks)) +
    (H^[(word a110Blocks).length]) (proj a110FrameCoeff)
  rw [iterate_proj, ← proj_add]
  congr 1
  decide

private theorem excluded_cell_of_exact_lattice_frame (b : OriginalStopping.Blocks) (q : Z4)
    (hq : IsA3 q) (hne : q ≠ 0)
    (he : fixedPoint = wordHomeomorph (word b) (latticeFramePoint q)) :
    fixedPoint ∉ planeCell b := by
  intro hp
  rw [he, planeCell_eq_homeomorph_image] at hp
  obtain ⟨z, hz, hze⟩ := hp
  have hframe : z = latticeFramePoint q := (wordHomeomorph (word b)).injective hze
  subst z
  have htile : proj q ∈ originalTile := by
    simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq, latticeFramePoint] using hz
  exact nonzero_a3_projection_not_mem_tile q hq hne htile

theorem fixedPoint_not_mem_a0_cell : fixedPoint ∉ planeCell a0Blocks :=
  excluded_cell_of_exact_lattice_frame a0Blocks a0FrameCoeff
    (by decide) (by decide) fixedPoint_eq_a0_lattice_frame

theorem fixedPoint_not_mem_a110_cell : fixedPoint ∉ planeCell a110Blocks :=
  excluded_cell_of_exact_lattice_frame a110Blocks a110FrameCoeff
    (by decide) (by decide) fixedPoint_eq_a110_lattice_frame

private theorem whole_root_frame_subset_cell (b : OriginalStopping.Blocks) (r : Fin 12) :
    wordHomeomorph (word b) '' planeRoot r ⊆ planeCell b := by
  rw [planeCell_eq_homeomorph_image]
  apply image_mono
  intro z hz
  change (z : R4) ∈ translatedTile 0
  rw [translatedTile_zero]
  exact hz.1

theorem fixedPoint_not_mem_D1 : fixedPoint ∉ D1 := by
  intro hx
  rw [D1_eq_whole_root9_image] at hx
  exact fixedPoint_not_mem_a0_cell (whole_root_frame_subset_cell a0Blocks 9 hx)

theorem fixedPoint_not_mem_D2 : fixedPoint ∉ D2 :=
  fun hx => fixedPoint_not_mem_a0_cell hx.1

theorem fixedPoint_not_mem_D3 : fixedPoint ∉ D3 :=
  fun hx => fixedPoint_not_mem_a110_cell hx.1

theorem fixedPoint_not_mem_D4 : fixedPoint ∉ D4 := by
  intro hx
  rw [D4_eq_whole_root10_image] at hx
  exact fixedPoint_not_mem_a0_cell (whole_root_frame_subset_cell a0Blocks 10 hx)

theorem fixedPoint_not_mem_portPiece (i : Fin 4) : fixedPoint ∉ portPiece i := by
  fin_cases i
  · exact fixedPoint_not_mem_D1
  · exact fixedPoint_not_mem_D2
  · exact fixedPoint_not_mem_D3
  · exact fixedPoint_not_mem_D4

/-- The same exclusion holds for every complete forward disk image. -/
theorem fixedPoint_not_mem_iterated_portPiece (j : ℕ) (i : Fin 4) :
    fixedPoint ∉ (g^[j]) '' portPiece i := by
  rintro ⟨z, hz, hze⟩
  have he : z = fixedPoint :=
    (g.injective.iterate j) (hze.trans (iterate_fixedPoint j).symm)
  exact fixedPoint_not_mem_portPiece i (he ▸ hz)

end RauzyN4.R148ActualRecursivePortExcludedFixedPoint
