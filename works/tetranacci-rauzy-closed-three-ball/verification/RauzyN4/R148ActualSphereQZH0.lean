import RauzyN4.R148CompactComplementIndex
import RauzyN4.R148ActualSphereSides
import RauzyN4.R148QZReducedH0
import Mathlib.Topology.Homeomorph.Lemmas

/-! Transport of the actual two-sided QZ reduced-H0 pro-zero system to S³.

Each homeomorphism is the restriction of the single specified map
`planeToSphere`; consequently it commutes with the actual inclusions at
different indices.  The resulting zero maps have the literal sphere
subspaces `inside ∩ window p n` and `outside ∩ window p n` as their targets.
One common later index kills both maps.  Neither side is assumed globally
connected, and no degree-one statement is used.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148ActualSphereQZH0

open BoundaryPunctureExhaustion
open R148ActualSphereCompactification R148ActualSphereSides
open R148QZReducedH0
open IntegerHomology (setInclusion sideBall sideBall_mono)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem window_subset_range (p : BoundarySpace) (n : ℕ) :
    window p n ⊆ Set.range planeToSphere := by
  rintro y ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

theorem insideWindow_subset_range (p : BoundarySpace) (n : ℕ) :
    inside ∩ window p n ⊆ Set.range planeToSphere :=
  fun _ hy => window_subset_range p n hy.2

theorem outsideWindow_subset_range (p : BoundarySpace) (n : ℕ) :
    outside ∩ window p n ⊆ Set.range planeToSphere :=
  fun _ hy => window_subset_range p n hy.2

/-- The literal original inside side-ball is the literal inside sphere window. -/
def insideWindowHomeomorph (p : BoundarySpace) (n : ℕ) :
    sideBall (interior (planeTranslate 0)) p.val (εn n) ≃ₜ
      (inside ∩ window p n : Set SphereThree) :=
  (Homeomorph.setCongr (inside_window_preimage p n).symm).trans
    (planeToSphere_isOpenEmbedding.isEmbedding.homeomorphOfSubsetRange
      (insideWindow_subset_range p n))

/-- The literal original outside side-ball is the literal outside sphere window. -/
def outsideWindowHomeomorph (p : BoundarySpace) (n : ℕ) :
    sideBall ((planeTranslate 0)ᶜ) p.val (εn n) ≃ₜ
      (outside ∩ window p n : Set SphereThree) :=
  (Homeomorph.setCongr (outside_window_preimage p n).symm).trans
    (planeToSphere_isOpenEmbedding.isEmbedding.homeomorphOfSubsetRange
      (outsideWindow_subset_range p n))

/-- The forward map is the same specified ambient map at every index. -/
@[simp] theorem insideWindowHomeomorph_val (p : BoundarySpace) (n : ℕ)
    (x : sideBall (interior (planeTranslate 0)) p.val (εn n)) :
    (insideWindowHomeomorph p n x).val = planeToSphere x.val := rfl

@[simp] theorem outsideWindowHomeomorph_val (p : BoundarySpace) (n : ℕ)
    (x : sideBall ((planeTranslate 0)ᶜ) p.val (εn n)) :
    (outsideWindowHomeomorph p n x).val = planeToSphere x.val := rfl

theorem insideWindow_mono (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m) :
    inside ∩ window p m ⊆ inside ∩ window p n := by
  intro y hy
  exact ⟨hy.1, window_antitone p hnm hy.2⟩

theorem outsideWindow_mono (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m) :
    outside ∩ window p m ⊆ outside ∩ window p n := by
  intro y hy
  exact ⟨hy.1, window_antitone p hnm hy.2⟩

/-- The two routes are equal as actual continuous maps, not merely on homology. -/
theorem insideWindow_inclusion_square (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m) :
    setInclusion (sideBall_mono (interior (planeTranslate 0)) p.val (εn_antitone hnm)) ≫
        (TopCat.isoOfHomeo (insideWindowHomeomorph p n)).hom =
      (TopCat.isoOfHomeo (insideWindowHomeomorph p m)).hom ≫
        setInclusion (insideWindow_mono p hnm) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (insideWindowHomeomorph p n
      ⟨x.val, sideBall_mono (interior (planeTranslate 0)) p.val
        (εn_antitone hnm) x.property⟩).val = (insideWindowHomeomorph p m x).val
  rw [insideWindowHomeomorph_val, insideWindowHomeomorph_val]

theorem outsideWindow_inclusion_square (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m) :
    setInclusion (sideBall_mono ((planeTranslate 0)ᶜ) p.val (εn_antitone hnm)) ≫
        (TopCat.isoOfHomeo (outsideWindowHomeomorph p n)).hom =
      (TopCat.isoOfHomeo (outsideWindowHomeomorph p m)).hom ≫
        setInclusion (outsideWindow_mono p hnm) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (outsideWindowHomeomorph p n
      ⟨x.val, sideBall_mono ((planeTranslate 0)ᶜ) p.val
        (εn_antitone hnm) x.property⟩).val = (outsideWindowHomeomorph p m x).val
  rw [outsideWindowHomeomorph_val, outsideWindowHomeomorph_val]

/-- Apply actual QZ reduced singular H0 to the specified inside homeomorphism. -/
def insideWindowReducedZeroIso (p : BoundarySpace) (n : ℕ) :
    reducedZero (TopCat.of (sideBall (interior (planeTranslate 0)) p.val (εn n))) ≅
      reducedZero (TopCat.of (inside ∩ window p n : Set SphereThree)) :=
  reducedZeroFunctor.mapIso (TopCat.isoOfHomeo (insideWindowHomeomorph p n))

def outsideWindowReducedZeroIso (p : BoundarySpace) (n : ℕ) :
    reducedZero (TopCat.of (sideBall ((planeTranslate 0)ᶜ) p.val (εn n))) ≅
      reducedZero (TopCat.of (outside ∩ window p n : Set SphereThree)) :=
  reducedZeroFunctor.mapIso (TopCat.isoOfHomeo (outsideWindowHomeomorph p n))

/-- Functoriality preserves the square for the literal inside inclusion. -/
theorem insideWindow_reducedZero_square (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m) :
    reducedZeroMap
        (setInclusion (sideBall_mono (interior (planeTranslate 0)) p.val (εn_antitone hnm))) ≫
      (insideWindowReducedZeroIso p n).hom =
        (insideWindowReducedZeroIso p m).hom ≫
          reducedZeroMap (setInclusion (insideWindow_mono p hnm)) := by
  change reducedZeroMap _ ≫ reducedZeroMap _ = reducedZeroMap _ ≫ reducedZeroMap _
  rw [← reducedZeroMap_comp, ← reducedZeroMap_comp, insideWindow_inclusion_square p hnm]

theorem outsideWindow_reducedZero_square (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m) :
    reducedZeroMap
        (setInclusion (sideBall_mono ((planeTranslate 0)ᶜ) p.val (εn_antitone hnm))) ≫
      (outsideWindowReducedZeroIso p n).hom =
        (outsideWindowReducedZeroIso p m).hom ≫
          reducedZeroMap (setInclusion (outsideWindow_mono p hnm)) := by
  change reducedZeroMap _ ≫ reducedZeroMap _ = reducedZeroMap _ ≫ reducedZeroMap _
  rw [← reducedZeroMap_comp, ← reducedZeroMap_comp, outsideWindow_inclusion_square p hnm]

/-- Cancellation of the actual induced homeomorphism transports zero of this map. -/
theorem insideWindow_reducedZeroMap_eq_zero (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m)
    (hzero : reducedZeroMap
      (setInclusion (sideBall_mono (interior (planeTranslate 0)) p.val (εn_antitone hnm))) = 0) :
    reducedZeroMap (setInclusion (insideWindow_mono p hnm)) = 0 := by
  have h := insideWindow_reducedZero_square p hnm
  rw [hzero, zero_comp] at h
  apply (cancel_epi (insideWindowReducedZeroIso p m).hom).1
  simpa only [comp_zero] using h.symm

theorem outsideWindow_reducedZeroMap_eq_zero (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m)
    (hzero : reducedZeroMap
      (setInclusion (sideBall_mono ((planeTranslate 0)ᶜ) p.val (εn_antitone hnm))) = 0) :
    reducedZeroMap (setInclusion (outsideWindow_mono p hnm)) = 0 := by
  have h := outsideWindow_reducedZero_square p hnm
  rw [hzero, zero_comp] at h
  apply (cancel_epi (outsideWindowReducedZeroIso p m).hom).1
  simpa only [comp_zero] using h.symm

/-- One actual later sphere window kills both actual side inclusion maps. -/
theorem boundary_two_sided_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (insideWindow_mono p hnm)) = 0 ∧
      reducedZeroMap (setInclusion (outsideWindow_mono p hnm)) = 0 := by
  intro n
  obtain ⟨m, hnm, hi, ho⟩ := R148QZReducedH0.boundary_two_sided_reducedZero_proZero p n
  exact ⟨m, hnm, insideWindow_reducedZeroMap_eq_zero p hnm hi,
    outsideWindow_reducedZeroMap_eq_zero p hnm ho⟩

theorem boundary_inside_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (insideWindow_mono p hnm)) = 0 := by
  intro n
  obtain ⟨m, hnm, hi, _⟩ := boundary_two_sided_reducedZero_proZero p n
  exact ⟨m, hnm, hi⟩

theorem boundary_outside_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (outsideWindow_mono p hnm)) = 0 := by
  intro n
  obtain ⟨m, hnm, _, ho⟩ := boundary_two_sided_reducedZero_proZero p n
  exact ⟨m, hnm, ho⟩

end RauzyN4.R148ActualSphereQZH0
