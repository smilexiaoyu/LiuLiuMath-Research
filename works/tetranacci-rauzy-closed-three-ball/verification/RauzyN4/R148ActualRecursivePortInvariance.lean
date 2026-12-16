import RauzyN4.R148ActualRecursivePortAffine
import RauzyN4.R148ActualCofinalStoppingCores
import Mathlib.Tactic

/-!
  Actual forward invariance for the recursive port carrier.

  The preceding affine module supplies the literal whole cells `A`, `B`,
  `F`, `G`, `D1`--`D4`, the homeomorphism `g`, and whole-`Blocks` image
  transport.  This file only adds the consequence that the transported
  overlap remains in the original overlap.  The containment is obtained from
  the actual complete-word child theorem in
  `RauzyN4.R148ActualCofinalStoppingCores`; no finite address or caller
  geometry certificate is introduced.

  A full four-piece equality for `F` is intentionally not asserted here:
  the remaining contact-pruning equalities require separate exact source
  certificates.
-/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualRecursivePortInvariance
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

open RauzyN4.OriginalStopping
open RauzyN4.R148ActualRecursivePortAffine
open RauzyN4.R148ActualCofinalStoppingCores

abbrev Blocks := OriginalStopping.Blocks

/- The empty suffix identifies the imported literal coarse cells. -/
theorem cellA_nil : cellA [] = A := by
  rfl

theorem cellB_nil : cellB [] = B := by
  rfl

theorem cellB1110_nil :
    cellB1110 [] = planeCell (bBlocks ++ tBlocks) := by
  rfl

/- This is the exact child containment used below. -/
theorem childB1110_subset_B :
    cellB1110 [] ⊆ B := by
  change planeCell (bBlocks ++ tBlocks) ⊆ planeCell bBlocks
  exact planeCell_append_subset bBlocks tBlocks

/- A homeomorphism sends the intersection to the intersection of its images.
   The two images are supplied by the preceding actual affine bridge. -/
theorem g_image_F :
    g '' F = A ∩ cellB1110 [] := by
  change g '' (A ∩ B) = A ∩ cellB1110 []
  rw [image_inter g.injective]
  change g '' cellA [] ∩ g '' cellB [] = A ∩ cellB1110 []
  rw [g_image_cellA, g_image_cellB]
  exact Set.inter_comm _ _

theorem g_image_F_subset_F : g '' F ⊆ F := by
  intro x hx
  rw [g_image_F] at hx
  change x ∈ A ∩ B
  exact ⟨hx.1, childB1110_subset_B hx.2⟩

/- Iterate images are written with the actual successor orientation of
   `Function.iterate_succ_apply`. -/
theorem iterate_succ_image (j : ℕ) (E : Set stablePlane) :
    (g^[j+1]) '' E = (g^[j]) '' (g '' E) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Function.iterate_succ_apply]
    exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [Function.iterate_succ_apply]

theorem iterate_image_subset_F (j : ℕ) :
    (g^[j]) '' F ⊆ F := by
  induction j with
  | zero =>
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      simpa only [Function.iterate_zero, id_eq] using hx
  | succ j ih =>
      calc
        (g^[j+1]) '' F = (g^[j]) '' (g '' F) :=
          iterate_succ_image j F
        _ ⊆ (g^[j]) '' F := image_mono g_image_F_subset_F
        _ ⊆ F := ih

theorem iterate_image_nested (j : ℕ) :
    (g^[j+1]) '' F ⊆ (g^[j]) '' F := by
  rw [iterate_succ_image]
  exact image_mono g_image_F_subset_F

/- Each named port piece is an actual subset of F.  The only input is the
   whole-cell append containment, applied to the literal complete suffix. -/
theorem D1_subset_F : D1 ⊆ F := by
  intro x hx
  change x ∈ A ∩ planeCell (bBlocks ++ [0, 1]) at hx
  change x ∈ A ∩ B
  exact ⟨hx.1, planeCell_append_subset bBlocks [0, 1] hx.2⟩

theorem D2_subset_F : D2 ⊆ F := by
  intro x hx
  change x ∈ planeCell (aBlocks ++ [0]) ∩
    planeCell (bBlocks ++ [0, 2]) at hx
  change x ∈ A ∩ B
  exact ⟨planeCell_append_subset aBlocks [0] hx.1,
    planeCell_append_subset bBlocks [0, 2] hx.2⟩

theorem D3_subset_F : D3 ⊆ F := by
  intro x hx
  change x ∈ planeCell (aBlocks ++ [2]) ∩
    planeCell (bBlocks ++ [0, 2]) at hx
  change x ∈ A ∩ B
  exact ⟨planeCell_append_subset aBlocks [2] hx.1,
    planeCell_append_subset bBlocks [0, 2] hx.2⟩

theorem D4_subset_F : D4 ⊆ F := by
  intro x hx
  change x ∈ A ∩ planeCell (bBlocks ++ [2]) at hx
  change x ∈ A ∩ B
  exact ⟨hx.1, planeCell_append_subset bBlocks [2] hx.2⟩

theorem iterate_image_subset_F_of_subset {E : Set stablePlane}
    (hE : E ⊆ F) (j : ℕ) : (g^[j]) '' E ⊆ F :=
  (image_mono hE).trans (iterate_image_subset_F j)

theorem iterate_image_D1_subset_F (j : ℕ) :
    (g^[j]) '' D1 ⊆ F :=
  iterate_image_subset_F_of_subset D1_subset_F j

theorem iterate_image_D2_subset_F (j : ℕ) :
    (g^[j]) '' D2 ⊆ F :=
  iterate_image_subset_F_of_subset D2_subset_F j

theorem iterate_image_D3_subset_F (j : ℕ) :
    (g^[j]) '' D3 ⊆ F :=
  iterate_image_subset_F_of_subset D3_subset_F j

theorem iterate_image_D4_subset_F (j : ℕ) :
    (g^[j]) '' D4 ⊆ F :=
  iterate_image_subset_F_of_subset D4_subset_F j

/- The exact inherited literal package is kept visible to downstream checks. -/
theorem inherited_literal_port_sets :
    A = planeCell aBlocks ∧ B = planeCell bBlocks ∧
      F = A ∩ B ∧ R148ActualRecursivePortAffine.G = F ∩ interior (A ∪ B) ∧
      D1 = A ∩ planeCell b010Blocks ∧
      D2 = planeCell a0Blocks ∩ planeCell b0110Blocks ∧
      D3 = planeCell a110Blocks ∩ planeCell b0110Blocks ∧
      D4 = A ∩ planeCell b110Blocks := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end RauzyN4.R148ActualRecursivePortInvariance
