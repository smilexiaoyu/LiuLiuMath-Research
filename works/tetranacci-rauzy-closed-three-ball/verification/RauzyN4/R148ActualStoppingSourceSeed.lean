import RauzyN4.R148ActualSafeStoppingRemainders
import RauzyN4.R148ActualCofinalStoppingCores

/-!
  All-q actual ancestor and source-seed identities.

  This file only uses the actual complete `Blocks`/`StopsAt` language and the
  existing whole-cell refinement/non-invasion APIs.  It does not use the
  not-yet-proved whole-cell safe iff empty-boundary-history reverse, a finite
  row certificate, or a caller-supplied source predicate.
-/
noncomputable section
open Set
namespace RauzyN4.R148ActualStoppingSourceSeed

open RauzyN4.OriginalStopping
open RauzyN4.R148ActualSafeStoppingRemainders
open RauzyN4.R148ActualStoppingLayerHit
open RauzyN4.R148ActualCofinalStoppingCores

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- A complete child at level `q+1` is cut to its previous complete block exactly
when that block ends at the old level `q`; otherwise the old stopping block is
retained as the ancestor. -/
def cutAncestor (q : ℕ) (v : Blocks) : Blocks :=
  if (word v.dropLast).length = q then v.dropLast else v

/-- The actual whole-cell source-seed label at level `q`. -/
def sourceSeed (U : Set stablePlane) (q : ℕ) (v : Blocks) : Prop :=
  planeCell (cutAncestor q v) ⊆ U

/-- A small arithmetic adapter: a complete word has length zero exactly when
the block list is empty. -/
theorem word_length_zero_iff (b : Blocks) :
    (word b).length = 0 ↔ b = [] := by
  constructor
  · intro hb
    have hle := blocks_length_le_word_length b
    have hbl : b.length = 0 := by omega
    exact List.length_eq_zero_iff.mp hbl
  · intro hb
    simp [hb]

theorem stopsAt_cutAncestor {q : ℕ} {v : Blocks}
    (hv : StopsAt (q + 1) v) :
    StopsAt q (cutAncestor q v) := by
  classical
  have hvne : v ≠ [] := by
    intro hv0
    have hz := hv.empty_iff.mp hv0
    omega
  have hdrop_empty_iff :
      v.dropLast = [] ↔ (word v.dropLast).length = 0 :=
    (word_length_zero_iff v.dropLast).symm
  by_cases hcut : (word v.dropLast).length = q
  · rw [cutAncestor, if_pos hcut]
    refine ⟨?_, ?_, ?_⟩
    · omega
    · constructor
      · intro hnil
        have hz := hdrop_empty_iff.mp hnil
        omega
      · intro hzero
        apply hdrop_empty_iff.mpr
        omega
    · intro hne
      have hdecomp := word_dropLast_decomposition v.dropLast hne
      have hlen := congrArg List.length hdecomp
      simp only [List.length_append, returnWord_length] at hlen
      omega
  · rw [cutAncestor, if_neg hcut]
    have hqpos : 0 < q := by
      by_contra hqnot
      have hqzero : q = 0 := by omega
      have hprev := hv.previous_lt hvne
      have hzero : (word v.dropLast).length = 0 := by omega
      exact hcut (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have hlow := hv.length_lower
      omega
    · constructor
      · intro hv0
        have hz := hv.empty_iff.mp hv0
        omega
      · intro hqzero
        have hprev := hv.previous_lt hvne
        have hzero : (word v.dropLast).length = 0 := by omega
        exact (hcut (by omega)).elim
    · intro hne
      have hprev := hv.previous_lt hne
      omega

/-- Every actual level-`q+1` child whole cell is contained in the whole cell
of its cut ancestor. -/
theorem planeCell_cutAncestor_subset {q : ℕ} {v : Blocks}
    (hv : StopsAt (q + 1) v) :
    planeCell v ⊆ planeCell (cutAncestor q v) := by
  classical
  have hvne : v ≠ [] := by
    intro hv0
    have hz := hv.empty_iff.mp hv0
    omega
  by_cases hcut : (word v.dropLast).length = q
  · rw [cutAncestor, if_pos hcut]
    intro x hx
    have hsplit : v.dropLast ++ [v.getLast hvne] = v :=
      List.dropLast_append_getLast hvne
    have hx' : x ∈ planeCell (v.dropLast ++ [v.getLast hvne]) := by
      simpa only [hsplit] using hx
    exact planeCell_append_subset _ _ hx'
  · rw [cutAncestor, if_neg hcut]

/-- The refined safe layer is exactly the source-seed label, for every actual
`StopsAt (q+1)` block and every set `U`. -/
theorem mem_refinedWords_safeWords_iff_sourceSeed
    (U : Set stablePlane) (q : ℕ) {v : Blocks}
    (hv : StopsAt (q + 1) v) :
    v ∈ refinedWords (safeWords U q) (q + 1) ↔ sourceSeed U q v := by
  classical
  have hvmem : v ∈ stoppingWords (q + 1) :=
    (mem_stoppingWords (q + 1) v).mpr hv
  have hanc : StopsAt q (cutAncestor q v) := stopsAt_cutAncestor hv
  have hancmem : cutAncestor q v ∈ stoppingWords q :=
    (mem_stoppingWords q _).mpr hanc
  have hchild : planeCell v ⊆ planeCell (cutAncestor q v) :=
    planeCell_cutAncestor_subset hv
  constructor
  · intro href
    have hcell : planeCell v ⊆ selectedLayer (safeWords U q) :=
      (Finset.mem_filter.mp href).2
    change planeCell (cutAncestor q v) ⊆ U
    by_cases hcut : (word v.dropLast).length = q
    · obtain ⟨x, hx⟩ := (planeCell_interior_isPathConnected v).nonempty
      have hxchild : x ∈ planeCell v := interior_subset hx
      have hxselected : x ∈ selectedLayer (safeWords U q) := hcell hxchild
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hxselected
      have hpsafe := Finset.mem_filter.mp hp
      have hxancestor : x ∈ interior (planeCell (cutAncestor q v)) :=
        interior_mono hchild hx
      by_cases hsame : cutAncestor q v = p
      · subst p
        exact hpsafe.2
      · exact (Set.disjoint_left.mp
          (stopping_layer_non_invasion q (cutAncestor q v) p hancmem
            hpsafe.1 hsame)
          hxancestor hxp).elim
    · have hsafe : planeCell v ⊆ U := by
        intro x hx
        exact safeCore_subset U q (hcell hx)
      simpa only [cutAncestor, if_neg hcut] using hsafe
  · intro hseed
    change planeCell (cutAncestor q v) ⊆ U at hseed
    apply Finset.mem_filter.mpr
    refine ⟨hvmem, ?_⟩
    intro x hx
    exact Set.mem_iUnion₂.mpr
      ⟨cutAncestor q v,
        Finset.mem_filter.mpr ⟨hancmem, hseed⟩,
        hchild hx⟩

/-- The source seed as a concrete finite label family. -/
def sourceSeedWords (U : Set stablePlane) (q : ℕ) : Finset Blocks :=
  refinedWords (safeWords U q) (q + 1)

theorem mem_sourceSeedWords_iff
    (U : Set stablePlane) (q : ℕ) {v : Blocks}
    (hv : StopsAt (q + 1) v) :
    v ∈ sourceSeedWords U q ↔ sourceSeed U q v := by
  unfold sourceSeedWords
  exact mem_refinedWords_safeWords_iff_sourceSeed U q hv

/-- The actual primitive new-domain predicate: a safe level-`q+1` cell whose
cut ancestor is not a safe source seed. -/
def primitiveNew (U : Set stablePlane) (q : ℕ) (v : Blocks) : Prop :=
  StopsAt (q + 1) v ∧ planeCell v ⊆ U ∧ ¬ sourceSeed U q v

/-- Primitive new cells are exactly complete one-block extensions of an old
level-`q` prefix that was unsafe while the child is safe. -/
theorem primitiveNew_iff_explicit_prefix
    (U : Set stablePlane) (q : ℕ) {v : Blocks}
    (hv : StopsAt (q + 1) v) :
    primitiveNew U q v ↔
      ∃ p : Blocks, ∃ i : Coloured.Colour,
        v = p ++ [i] ∧
        (word p).length = q ∧
        ¬ planeCell p ⊆ U ∧
        planeCell v ⊆ U := by
  constructor
  · rintro ⟨_, hvU, hnot⟩
    have hcut : (word v.dropLast).length = q := by
      by_contra hne
      apply hnot
      change planeCell (cutAncestor q v) ⊆ U
      rw [cutAncestor, if_neg hne]
      exact hvU
    have hvne : v ≠ [] := by
      intro hv0
      have hz := hv.empty_iff.mp hv0
      omega
    refine ⟨v.dropLast, v.getLast hvne,
      (List.dropLast_append_getLast hvne).symm, hcut, ?_, hvU⟩
    intro hp
    apply hnot
    change planeCell (cutAncestor q v) ⊆ U
    rw [cutAncestor, if_pos hcut]
    exact hp
  · rintro ⟨p, i, hvsplit, hplen, hpU, hvU⟩
    refine ⟨hv, hvU, ?_⟩
    change ¬ planeCell (cutAncestor q v) ⊆ U
    intro hseed
    apply hpU
    have hdrop : v.dropLast = p := by
      rw [hvsplit, List.dropLast_append_of_ne_nil (by simp)]
      simp
    have hancestor : cutAncestor q v = p := by
      rw [cutAncestor, hdrop, if_pos hplen]
    simpa only [hancestor] using hseed

end RauzyN4.R148ActualStoppingSourceSeed
