import RauzyN4.OriginalStoppingCylinderBounds
import RauzyN4.PrincipalArcEquation
import Mathlib.Tactic

/-!
  The two whole stopping cells used by the recursive-port calculation.

  This file is deliberately algebraic.  `aBlocks`, `bBlocks`, and `tBlocks`
  are complete return-block lists, so every suffix below is a genuine whole
  cell, rather than a finite address representative.  The only continuation
  statement made here is the affine transport of these whole cells.  No
  connectedness, density, finite-port, simply-connectedness, or ball claim is
  inferred from the transport.
-/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualRecursivePortAffine
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open RauzyN4.OriginalStopping
open RauzyN4.AffineCylinderInteriors

abbrev Blocks := OriginalStopping.Blocks

/- The words in the written recursive-port calculation.  In particular,
   `word` expands through `returnWord` before any affine map is used. -/
def aBlocks : Blocks := [0, 0, 0, 0, 2]
def bBlocks : Blocks := [2, 0, 0]
def tBlocks : Blocks := [3]

def aWord : PairWord := OriginalStopping.word aBlocks
def bWord : PairWord := OriginalStopping.word bBlocks
def tWord : PairWord := OriginalStopping.word tBlocks

theorem aWord_returnWord :
    aWord = returnWord 0 ++ returnWord 0 ++ returnWord 0 ++
      returnWord 0 ++ returnWord 2 := by
  rfl

theorem bWord_returnWord :
    bWord = returnWord 2 ++ returnWord 0 ++ returnWord 0 := by
  rfl

theorem tWord_returnWord : tWord = returnWord 3 := by
  rfl

def aShift : Z4 := ![23, 12, 6, 3]
def bShift : Z4 := ![2, 1, 0, 0]
def tShift : Z4 := ![4, 2, 1, 0]

theorem aWord_length : aWord.length = 7 := by decide
theorem bWord_length : bWord.length = 5 := by decide
theorem tWord_length : tWord.length = 4 := by decide

theorem aWord_shift : wordShift aWord = aShift := by decide
theorem bWord_shift : wordShift bWord = bShift := by decide
theorem tWord_shift : wordShift tWord = tShift := by decide

/- Whole cells and the literal overlap/port notation. -/
def A : Set stablePlane := planeCell aBlocks
def B : Set stablePlane := planeCell bBlocks
def F : Set stablePlane := A ∩ B
def G : Set stablePlane := F ∩ interior (A ∪ B)

def b010Blocks : Blocks := bBlocks ++ [0, 1]
def b0110Blocks : Blocks := bBlocks ++ [0, 2]
def b110Blocks : Blocks := bBlocks ++ [2]
def a0Blocks : Blocks := aBlocks ++ [0]
def a110Blocks : Blocks := aBlocks ++ [2]

def D1 : Set stablePlane := A ∩ planeCell b010Blocks
def D2 : Set stablePlane := planeCell a0Blocks ∩ planeCell b0110Blocks
def D3 : Set stablePlane := planeCell a110Blocks ∩ planeCell b0110Blocks
def D4 : Set stablePlane := A ∩ planeCell b110Blocks

/- The ambient transport is hA ∘ hB⁻¹. -/
def hA : stablePlane ≃ₜ stablePlane := wordHomeomorph aWord
def hB : stablePlane ≃ₜ stablePlane := wordHomeomorph bWord
def h1110 : stablePlane ≃ₜ stablePlane := wordHomeomorph tWord
def g : stablePlane ≃ₜ stablePlane := hB.symm.trans hA

theorem wordHomeomorph_formula (w : PairWord) (x : stablePlane) :
    (wordHomeomorph w x : R4) =
      proj (wordShift w) + (H^[w.length]) (x : R4) := by
  rw [wordHomeomorph_val, affineWord_formula]

/- The inverse formula uses the actual stable-plane inverse G, not an
   unproved formal inverse on all of R4. -/
private theorem G_H_iterate_local (n : ℕ) {x : R4}
    (hx : x ∈ stablePlane) : (RauzyN4.G^[n]) ((H^[n]) x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply' H,
        Function.iterate_succ_apply RauzyN4.G,
        G_H, P_eq_self (iterate_mem_plane hx n), ih]

theorem wordHomeomorph_symm_formula (w : PairWord) (x : stablePlane) :
    ((wordHomeomorph w).symm x : R4) =
      (RauzyN4.G^[w.length]) ((x : R4) - proj (wordShift w)) := by
  let z : stablePlane := (wordHomeomorph w).symm x
  have hz : (x : R4) = proj (wordShift w) +
      (H^[w.length]) (z : R4) := by
    have h := wordHomeomorph_formula w z
    rw [(wordHomeomorph w).apply_symm_apply x] at h
    exact h
  have hsub : (x : R4) - proj (wordShift w) =
      (H^[w.length]) (z : R4) := by
    rw [hz]
    abel
  have hback := congrArg (RauzyN4.G^[w.length]) hsub
  exact (hback.trans (G_H_iterate_local w.length z.property)).symm

/- The finite affine calculation.  This is the exact equality behind the
   second continuation; the concrete integer vectors are retained in the
   statement so that the coefficient calculation cannot be hidden. -/
theorem affine_shift_identity :
    aShift + (integerM^[2]) (aShift - bShift) =
      bShift + (integerM^[5]) tShift := by decide

theorem projected_shift_identity :
    proj aShift + (H^[2]) (proj aShift - proj bShift) =
      proj bShift + (H^[5]) (proj tShift) := by
  calc
    proj aShift + (H^[2]) (proj aShift - proj bShift) =
        proj aShift + (H^[2]) (proj (aShift - bShift)) := by
          rw [proj_sub]
    _ = proj aShift + proj ((integerM^[2]) (aShift - bShift)) := by
          rw [iterate_proj]
    _ = proj (aShift + (integerM^[2]) (aShift - bShift)) := by
          rw [proj_add]
    _ = proj (bShift + (integerM^[5]) tShift) := by
          rw [affine_shift_identity]
    _ = proj bShift + proj ((integerM^[5]) tShift) := by
          rw [proj_add]
    _ = proj bShift + (H^[5]) (proj tShift) := by
          rw [iterate_proj]

private theorem H7_inverse_step (x : stablePlane) :
    (H^[7]) ((RauzyN4.G^[5])
        (proj aShift + (H^[7]) (x : R4) - proj bShift)) =
      (H^[2]) (proj aShift - proj bShift) + (H^[9]) (x : R4) := by
  have hpb : proj bShift ∈ stablePlane := by
    change total (P (latticeVec bShift)) = 0
    exact total_P _
  have hax : (hA x : R4) =
      proj aShift + (H^[7]) (x : R4) := by
    simpa [hA, aWord_length, aWord_shift] using
      wordHomeomorph_formula aWord x
  have hy : (proj aShift + (H^[7]) (x : R4) - proj bShift) ∈ stablePlane := by
    have hh := stable_difference (hA x).property hpb
    rw [hax] at hh
    exact hh
  have hcancel :
      (H^[7]) ((RauzyN4.G^[5])
          (proj aShift + (H^[7]) (x : R4) - proj bShift)) =
        (H^[2]) (proj aShift + (H^[7]) (x : R4) - proj bShift) := by
    rw [show (7 : ℕ) = 2 + 5 by decide, Function.iterate_add_apply,
      H_G_iterate 5 hy]
  calc
    _ = (H^[2]) (proj aShift + (H^[7]) (x : R4) - proj bShift) := hcancel
    _ = (H^[2]) ((proj aShift - proj bShift) + (H^[7]) (x : R4)) := by
          congr 1
          abel
    _ = (H^[2]) (proj aShift - proj bShift) +
        (H^[2]) ((H^[7]) (x : R4)) := by rw [iterate_add]
    _ = (H^[2]) (proj aShift - proj bShift) + (H^[9]) (x : R4) := by
          rw [← Function.iterate_add_apply]

private theorem H5_translation_step (x : stablePlane) :
    (H^[5]) (proj tShift + (H^[4]) (x : R4)) =
      (H^[5]) (proj tShift) + (H^[9]) (x : R4) := by
  calc
    _ = (H^[5]) (proj tShift) + (H^[5]) ((H^[4]) (x : R4)) := by
          rw [iterate_add]
    _ = (H^[5]) (proj tShift) + (H^[9]) (x : R4) := by
          rw [← Function.iterate_add_apply]

/- The finite identity hA ∘ hB⁻¹ ∘ hA = hB ∘ h1110, now transported to
   every point of the whole original tile. -/
theorem g_comp_hA_eq_hB_comp_h1110 (x : stablePlane) :
    g (hA x) = hB (h1110 x) := by
  have hax : (hA x : R4) =
      proj aShift + (H^[7]) (x : R4) := by
    simpa [hA, aWord_length, aWord_shift] using
      wordHomeomorph_formula aWord x
  have hinv : (hB.symm (hA x) : R4) =
      (RauzyN4.G^[5]) ((hA x : R4) - proj bShift) := by
    simpa [hB, bWord_length, bWord_shift] using
      wordHomeomorph_symm_formula bWord (hA x)
  have houter : (hA (hB.symm (hA x)) : R4) =
      proj aShift + (H^[7]) (hB.symm (hA x) : R4) := by
    simpa [hA, aWord_length, aWord_shift] using
      wordHomeomorph_formula aWord (hB.symm (hA x))
  have htx : (h1110 x : R4) =
      proj tShift + (H^[4]) (x : R4) := by
    simpa [h1110, tWord_length, tWord_shift] using
      wordHomeomorph_formula tWord x
  have hright : (hB (h1110 x) : R4) =
      proj bShift + (H^[5]) (h1110 x : R4) := by
    simpa [hB, bWord_length, bWord_shift] using
      wordHomeomorph_formula bWord (h1110 x)
  apply Subtype.ext
  change (hA (hB.symm (hA x)) : R4) = (hB (h1110 x) : R4)
  rw [houter, hinv, hax, hright, htx]
  calc
    proj aShift + (H^[7]) ((RauzyN4.G^[5])
        (proj aShift + (H^[7]) (x : R4) - proj bShift)) =
        proj aShift + ((H^[2]) (proj aShift - proj bShift) +
          (H^[9]) (x : R4)) := by rw [H7_inverse_step]
    _ = (proj aShift + (H^[2]) (proj aShift - proj bShift)) +
          (H^[9]) (x : R4) := by abel
    _ = (proj bShift + (H^[5]) (proj tShift)) +
          (H^[9]) (x : R4) := by rw [projected_shift_identity]
    _ = proj bShift + ((H^[5]) (proj tShift) + (H^[9]) (x : R4)) := by
          abel
    _ = proj bShift + (H^[5]) (proj tShift + (H^[4]) (x : R4)) := by
          rw [H5_translation_step]

theorem hA_comp_hB_symm_comp_hA :
    hA.trans g = h1110.trans hB := by
  apply Homeomorph.ext
  intro x
  exact g_comp_hA_eq_hB_comp_h1110 x

/- The append transport is purely a whole-cell statement. -/
theorem wordHomeomorph_append (p q : PairWord) :
    wordHomeomorph (p ++ q) =
      (wordHomeomorph q).trans (wordHomeomorph p) := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  change (wordHomeomorph (p ++ q) x : R4) =
    (wordHomeomorph p (wordHomeomorph q x) : R4)
  simpa only [wordHomeomorph_val] using
    (affineWord_append p q (x : R4))

theorem wordHomeomorph_append_image (p q : PairWord) (S : Set stablePlane) :
    wordHomeomorph (p ++ q) '' S =
      wordHomeomorph p '' (wordHomeomorph q '' S) := by
  rw [wordHomeomorph_append]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨wordHomeomorph q y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem planeCell_append (p u : Blocks) :
    planeCell (p ++ u) = wordHomeomorph (word p) '' planeCell u := by
  calc
    planeCell (p ++ u) =
        wordHomeomorph (word (p ++ u)) '' planeTranslate 0 :=
      planeCell_eq_homeomorph_image _
    _ = wordHomeomorph (word p) ''
        (wordHomeomorph (word u) '' planeTranslate 0) := by
      rw [word_append, wordHomeomorph_append_image]
    _ = wordHomeomorph (word p) '' planeCell u := by
      rw [planeCell_eq_homeomorph_image]

def cellA (u : Blocks) : Set stablePlane := planeCell (aBlocks ++ u)
def cellB (u : Blocks) : Set stablePlane := planeCell (bBlocks ++ u)
def cellB1110 (u : Blocks) : Set stablePlane :=
  planeCell (bBlocks ++ tBlocks ++ u)

theorem cellA_image (u : Blocks) : cellA u = hA '' planeCell u := by
  simpa [cellA, hA, aWord] using planeCell_append aBlocks u

theorem cellB_image (u : Blocks) : cellB u = hB '' planeCell u := by
  simpa [cellB, hB, bWord] using planeCell_append bBlocks u

theorem cellB1110_image (u : Blocks) :
    cellB1110 u = hB '' (h1110 '' planeCell u) := by
  have happ : bBlocks ++ tBlocks ++ u = (bBlocks ++ tBlocks) ++ u := by
    simp [List.append_assoc]
  rw [show cellB1110 u = planeCell ((bBlocks ++ tBlocks) ++ u) by
      simpa [cellB1110] using congrArg planeCell happ]
  rw [planeCell_append, word_append, wordHomeomorph_append_image]
  rfl

theorem g_image_hB (S : Set stablePlane) :
    g '' (hB '' S) = hA '' S := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp [g]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hB x, ⟨x, hx, rfl⟩, by simp [g]⟩

theorem g_image_hA (S : Set stablePlane) :
    g '' (hA '' S) = hB '' (h1110 '' S) := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨h1110 x, ⟨x, hx, rfl⟩,
      (g_comp_hA_eq_hB_comp_h1110 x).symm⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨hA x, ⟨x, hx, rfl⟩, g_comp_hA_eq_hB_comp_h1110 x⟩

theorem g_image_cellB (u : Blocks) : g '' cellB u = cellA u := by
  rw [cellB_image, cellA_image, g_image_hB]

theorem g_image_cellA (u : Blocks) :
    g '' cellA u = cellB1110 u := by
  rw [cellA_image, cellB1110_image, g_image_hA]

end RauzyN4.R148ActualRecursivePortAffine
