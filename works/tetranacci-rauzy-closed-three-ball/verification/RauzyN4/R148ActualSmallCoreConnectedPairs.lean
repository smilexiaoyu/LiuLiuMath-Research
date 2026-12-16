import RauzyN4.R148ActualSmallCoreLabels
import RauzyN4.R148ActualSmallCorePairGeometry
import RauzyN4.R148ActualClosedSidesSimplyConnected

/-!
UNCOMPILED workspace candidate, 2026-10-22. Root owns every compilation.

The finite check is only integral word/frame arithmetic. The universal
whole-pair classification and actual model geometry then prove PC of every
nonempty I7/I8 pair. No archive component count is a premise, and no
triangle is inferred from pairwise contact. No pi1-zero result is asserted.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualSmallCoreConnectedPairs
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization
open R148ActualStoppingPairAdmissionBridge
open R148ActualSmallCoreLabels R148ActualSmallCorePairGeometry
open R148ActualSafeStoppingRemainders R148ActualClosedSidesSimplyConnected

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 100000

private def BadEqualFramesAbsent (A : Finset Blocks) : Prop :=
  ∀ b ∈ A, ∀ c ∈ A, b ≠ c → (word b).length = (word c).length →
    normalizedOffset (word b) (word c) ≠ modelOffset (.inl 7) ∧
      normalizedOffset (word b) (word c) ≠ modelOffset (.inl 9) ∧
        normalizedOffset (word b) (word c) ≠ modelOffset (.inl 11)

private theorem I7_bad_equal_frames_absent : BadEqualFramesAbsent I7Labels := by
  unfold BadEqualFramesAbsent
  decide +kernel

private theorem I8_bad_equal_frames_absent : BadEqualFramesAbsent I8Labels := by
  unfold BadEqualFramesAbsent
  decide +kernel

private theorem model_nonexceptional_of_frame
    {A : Finset Blocks} (hA : BadEqualFramesAbsent A)
    (b c : Blocks) (hb : b ∈ A) (hc : c ∈ A) (hne : b ≠ c)
    (hlen : (word b).length ≤ (word c).length) (m : ModelId)
    (hgap : modelGap m = (word c).length - (word b).length)
    (hoffset : normalizedOffset (word b) (word c) = modelOffset m) :
    NonexceptionalModel m := by
  have hbad (j : Fin 19) (hm : m = .inl j) :
      (word b).length = (word c).length := by
    subst m
    have hz : 0 = (word c).length - (word b).length := hgap
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    exact (hA b hb c hc hne (hbad 7 hm)).1 (hm ▸ hoffset)
  · intro hm
    exact (hA b hb c hc hne (hbad 9 hm)).2.1 (hm ▸ hoffset)
  · intro hm
    exact (hA b hb c hc hne (hbad 11 hm)).2.2 (hm ▸ hoffset)

private theorem whole_pair_empty_or_isPathConnected
    {q : ℕ} (hq : 0 < q) {A : Finset Blocks}
    (hA : BadEqualFramesAbsent A) (hstop : ∀ b ∈ A, StopsAt q b)
    (b c : Blocks) (hb : b ∈ A) (hc : c ∈ A) :
    planeCell b ∩ planeCell c = ∅ ∨
      IsPathConnected (planeCell b ∩ planeCell c) := by
  by_cases hbc : b = c
  · subst c
    right
    rw [inter_self]
    letI : SimplyConnectedSpace ↥(planeCell b) :=
      originalStoppingCell_simplyConnectedSpace b
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  rcases positive_threshold_stopping_pair_whole_classified hq b c
      (hstop b hb) (hstop c hc) with hempty |
      ⟨short, long, m, horient, hlen, hgap, hoffset, hwhole⟩
  · exact Or.inl hempty
  · have hs : short ∈ A := by
      rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb
      · exact hc
    have hl : long ∈ A := by
      rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · exact hb
    have hsl : short ≠ long := by
      rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbc
      · exact Ne.symm hbc
    have hm := model_nonexceptional_of_frame hA short long hs hl hsl
      hlen m hgap hoffset
    right
    rw [hwhole]
    exact (nonexceptional_model_isPathConnected m hm).image
      (wordHomeomorph (word short)).continuous_toFun

/-- Every actual pair of literal whole-safe I7 cells is empty or genuinely
path connected. Completeness of the literal family is proved in Labels. -/
theorem actual_I7_pairs_empty_or_isPathConnected
    (b c : Blocks) (hb : b ∈ I7Labels) (hc : c ∈ I7Labels) :
    planeCell b ∩ planeCell c = ∅ ∨
      IsPathConnected (planeCell b ∩ planeCell c) := by
  classical
  apply whole_pair_empty_or_isPathConnected (q := 7) (by omega)
    I7_bad_equal_frames_absent _ b c hb hc
  intro d hd
  have hs : d ∈ safeWords actualU 7 := by
    rw [actual_I7_safeWords_exact]
    exact hd
  exact (mem_stoppingWords 7 d).1 (Finset.mem_filter.mp hs).1

/-- Every actual pair of whole-safe I8 cells is empty or genuinely PC.
The theorem keeps all original infinite suffixes and all point aliases. -/
theorem actual_I8_pairs_empty_or_isPathConnected
    (b c : Blocks) (hb : b ∈ I8Labels) (hc : c ∈ I8Labels) :
    planeCell b ∩ planeCell c = ∅ ∨
      IsPathConnected (planeCell b ∩ planeCell c) := by
  classical
  apply whole_pair_empty_or_isPathConnected (q := 8) (by omega)
    I8_bad_equal_frames_absent _ b c hb hc
  intro d hd
  have hs : d ∈ safeWords actualU 8 := by
    rw [actual_I8_safeWords_exact]
    exact hd
  exact (mem_stoppingWords 8 d).1 (Finset.mem_filter.mp hs).1

/-- The two alternative one-cell fillings inherit the same actual pair PC
theorem. This is not a triangle/nerve or a loop-filling conclusion. -/
theorem actual_Q_pairs_empty_or_isPathConnected
    (j : Fin 2) (b c : Blocks)
    (hb : b ∈ (if j = 0 then Q1Labels else Q2Labels))
    (hc : c ∈ (if j = 0 then Q1Labels else Q2Labels)) :
    planeCell b ∩ planeCell c = ∅ ∨
      IsPathConnected (planeCell b ∩ planeCell c) := by
  apply actual_I8_pairs_empty_or_isPathConnected b c
  · by_cases hj : j = 0
    · exact actual_Q_labels_subset_I8.1 (by simpa only [if_pos hj] using hb)
    · exact actual_Q_labels_subset_I8.2 (by simpa only [if_neg hj] using hb)
  · by_cases hj : j = 0
    · exact actual_Q_labels_subset_I8.1 (by simpa only [if_pos hj] using hc)
    · exact actual_Q_labels_subset_I8.2 (by simpa only [if_neg hj] using hc)

end RauzyN4.R148ActualSmallCoreConnectedPairs
