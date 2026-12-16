import RauzyN4.R148ActualSmallCoreInsertionContacts
import RauzyN4.R148ActualFiniteCellInsertion
import RauzyN4.R148LocalBufferedCoreExactFilling

/-!
UNCOMPILED workspace candidate, 2026-10-22.

Literal actual I8 and both alternative one-cell I7 extensions are simply
connected by true complete-cell insertions. The old full prefix attachment
is proved PC in InsertionContacts, including every possible original tail.
No presentation/nerve equivalence, H1 rank, caller soundness, or classical
three-manifold theorem is used. The public zero maps have fixed actual
source/target sets and no topological hypotheses. No local buffered-core,
outside, all-q, or full open-interior conclusion is asserted here.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualSmallCorePi1Zero
open OriginalStopping AffineCylinderInteriors
open R148ActualSmallCoreLabels R148ActualSmallCoreBankWitnesses
open R148ActualSmallCoreInsertionContacts R148ActualFiniteCellInsertion
open R148ActualSafeStoppingRemainders R148LocalBufferedCoreExactFilling
open R148ActualStoppingLayerHit (selectedLayer)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private def shortSequence (p : SmallPatchId) (n : ℕ) (hn : n + 1 ≤ 82)
    (i : Fin (n + 1)) : Blocks :=
  smallCell p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩

private theorem short_sequence_prefix_exact
    (p : SmallPatchId) (n : ℕ) (hn : n + 1 ≤ 82) (k : ℕ) (hk : k ≤ n + 1) :
    finiteCellPrefix (shortSequence p n hn) k = smallBefore p k := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr
      ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, hbi⟩
  · intro hb
    obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hb
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    have hin : i.val < n + 1 := hik.trans_le hk
    let j : Fin (n + 1) := ⟨i.val, hin⟩
    have hcast : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ : SmallCellId) = i :=
      Fin.ext rfl
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, ?_⟩
    change smallCell p ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ = b
    rw [hcast]
    exact hbi

private theorem short_sequence_full_labels_exact
    (p : SmallPatchId) (n : ℕ) (hn : n + 1 ≤ 82)
    (hcount : smallPatchCount p = n + 1) :
    Finset.univ.image (shortSequence p n hn) = smallPatchLabels p := by
  classical
  have hfilter : (Finset.univ : Finset (Fin (n + 1))).filter
      (fun i => i.val < n + 1) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro i _
    exact i.isLt
  have hprefix := short_sequence_prefix_exact p n hn (n + 1) le_rfl
  simpa only [finiteCellPrefix, hfilter, smallBefore, smallPatchLabels, hcount]
    using hprefix

private theorem actual_small_patch_simplyConnectedSpace
    (p : SmallPatchId) (n : ℕ) (hn : n + 1 ≤ 82)
    (hcount : smallPatchCount p = n + 1) :
    SimplyConnectedSpace ↥(smallPatchSupport p) := by
  have hCells : ∀ i : Fin (n + 1), StopsAt 8 (shortSequence p n hn i) := by
    intro i
    apply actual_small_cell_stops p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
    simpa only [hcount] using i.isLt
  have hAttach : ∀ i : Fin (n + 1), 0 < i.val →
      IsPathConnected
        (selectedLayer (finiteCellPrefix (shortSequence p n hn) i.val) ∩
          planeCell (shortSequence p n hn i)) := by
    intro i hi
    rw [short_sequence_prefix_exact p n hn i.val (Nat.le_of_lt i.isLt)]
    apply actual_small_step_attachment_isPathConnected p
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ hi
    simpa only [hcount] using i.isLt
  have hsc := actual_finite_cell_sequence_simplyConnectedSpace 8 n
    (shortSequence p n hn) hCells hAttach
  rw [short_sequence_full_labels_exact p n hn hcount] at hsc
  rw [small_patch_support_eq_selectedLayer]
  exact hsc

/-- Genuine whole safeCore at level eight, for the actual original open tile. -/
theorem actual_I8_safeCore_simplyConnectedSpace :
    SimplyConnectedSpace ↥(safeCore (interior (planeTranslate 0)) 8) := by
  have hsc := actual_small_patch_simplyConnectedSpace 0 81 (by decide) (by decide)
  rw [actual_small_patch_support_exact.1] at hsc
  exact hsc

/-- The first actual one-cell extension, wholly contained in the original U. -/
theorem actual_Q1_simplyConnectedSpace :
    SimplyConnectedSpace
      ↥(safeCore (interior (planeTranslate 0)) 7 ∪
        planeCell ([0,0,0,0,2,1] : Blocks)) := by
  have hsc := actual_small_patch_simplyConnectedSpace 1 36 (by decide) (by decide)
  rw [actual_small_patch_support_exact.2.1] at hsc
  exact hsc

/-- The alternative actual one-cell extension; no second helper is required. -/
theorem actual_Q2_simplyConnectedSpace :
    SimplyConnectedSpace
      ↥(safeCore (interior (planeTranslate 0)) 7 ∪
        planeCell ([0,0,0,3,0] : Blocks)) := by
  have hsc := actual_small_patch_simplyConnectedSpace 2 36 (by decide) (by decide)
  rw [actual_small_patch_support_exact.2.2] at hsc
  exact hsc

theorem actual_I7_subset_I8 :
    safeCore (interior (planeTranslate 0)) 7 ⊆
      safeCore (interior (planeTranslate 0)) 8 :=
  subset_union_left.trans actual_Q1_subset_I8

/-- True mapOfEq of the SAME ambient-point inclusion, on ALL actual pi1
classes and ALL actual source basepoints. No safety or filling is assumed. -/
theorem actual_I7_into_I8_pi1_zero :
    BasedInclusionMapZero actual_I7_subset_I8 := by
  letI := actual_I8_safeCore_simplyConnectedSpace
  intro x hx7 hx8 g
  exact Subsingleton.elim _ _

theorem actual_I7_into_Q1_pi1_zero :
    BasedInclusionMapZero
      (show safeCore (interior (planeTranslate 0)) 7 ⊆
        safeCore (interior (planeTranslate 0)) 7 ∪
          planeCell ([0,0,0,0,2,1] : Blocks) from subset_union_left) := by
  letI := actual_Q1_simplyConnectedSpace
  intro x hx7 hxQ g
  exact Subsingleton.elim _ _

theorem actual_I7_into_Q2_pi1_zero :
    BasedInclusionMapZero
      (show safeCore (interior (planeTranslate 0)) 7 ⊆
        safeCore (interior (planeTranslate 0)) 7 ∪
          planeCell ([0,0,0,3,0] : Blocks) from subset_union_left) := by
  letI := actual_Q2_simplyConnectedSpace
  intro x hx7 hxQ g
  exact Subsingleton.elim _ _

end RauzyN4.R148ActualSmallCorePi1Zero
