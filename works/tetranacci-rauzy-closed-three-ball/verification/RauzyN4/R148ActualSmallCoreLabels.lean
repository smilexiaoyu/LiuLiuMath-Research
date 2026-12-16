import RauzyN4.R148ActualWholeCellSafety
import RauzyN4.R148ActualStoppingSourceSeed

/-!
Actual small safe-core label identities for the finite nonabelian zero-map
branch. UNCOMPILED workspace candidate, 2026-10-22.

The literal I7, I8 and R7,8 labels are a read-only transcription of the frozen
h4-marked-interior-core-tower-v1.json.  This module independently binds them
to ALL actual complete stopping words, through the actual boundary DFA and
the proved whole-cell safety iff.  It does not run or trust a Python
producer as a proof, and does not assert any fundamental-group vanishing.

Neither `safeWords` nor `stoppingWords` may be evaluated directly: both
involve Classical finite-set choices.  `stoppingEnum` below is a genuinely
computable complete enumeration, with a universal actual-word iff proof.
Only the resulting finite DFA filters are given to `decide +kernel`.
-/

noncomputable section
open Set

namespace RauzyN4.R148ActualSmallCoreLabels

open OriginalStopping R148ActualStoppingLayerHit R148ActualSafeStoppingRemainders
open R148ActualStoppingSourceSeed R148ActualWholeCellSafety
open R148BoundarySubsetData R148BoundarySubsetSemantics

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def actualU : Set stablePlane := interior (planeTranslate 0)

private theorem stopsAt_cons_iff (n : ℕ) (i : Coloured.Colour) (b : Blocks) :
    StopsAt (n + 1) (i :: b) ↔ StopsAt (n - i.val) b := by
  cases b with
  | nil =>
    constructor
    · intro h
      have hlength : n + 1 ≤ i.val + 1 := by
        simpa only [word_length_cons, word_nil, List.length_nil, Nat.add_zero]
          using h.length_lower
      have hzero : n - i.val = 0 := by omega
      refine ⟨?_, ?_, ?_⟩
      · change n - i.val ≤ 0
        omega
      · exact ⟨fun _ => hzero, fun _ => rfl⟩
      · intro hne
        exact (hne rfl).elim
    · intro h
      have hzero : n - i.val = 0 := h.empty_iff.mp rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [word_length_cons]
        simp only [word_nil, List.length_nil, Nat.add_zero]
        omega
      · constructor
        · intro hnil
          cases hnil
        · intro hn
          omega
      · intro _
        change 0 < n + 1
        omega
  | cons j b =>
    have hdrop :
        (word ((i :: j :: b).dropLast)).length =
          (i.val + 1) + (word ((j :: b).dropLast)).length := by
      simp only [List.dropLast_cons_cons, word_length_cons]
    constructor
    · intro h
      have hlength := h.length_lower
      rw [word_length_cons] at hlength
      have hprevious := h.previous_lt (by simp)
      rw [hdrop] at hprevious
      refine ⟨by omega, ?_, fun _ => by omega⟩
      constructor
      · intro hnil
        cases hnil
      · intro hzero
        omega
    · intro h
      have hlength := h.length_lower
      have hprevious := h.previous_lt (by simp)
      refine ⟨?_, ?_, ?_⟩
      · rw [word_length_cons]
        omega
      · constructor
        · intro hnil
          cases hnil
        · intro hn
          omega
      · intro _
        rw [hdrop]
        omega

/-- The complete first-return stopping code, without any classical finite
choice or any geometry in its evaluation. -/
def stoppingEnum : ℕ → Finset Blocks
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion (fun i : Coloured.Colour =>
      (stoppingEnum (n - i.val)).image (List.cons i))
termination_by n => n
decreasing_by omega

/-- Every actual complete block list is enumerated exactly when it has the
original StopsAt property.  No caller supplies a complete list. -/
theorem mem_stoppingEnum (q : ℕ) (b : Blocks) :
    b ∈ stoppingEnum q ↔ StopsAt q b := by
  induction q using Nat.strong_induction_on generalizing b with
  | h q ih =>
    cases q with
    | zero =>
      constructor
      · intro hb
        have hnil : b = [] := by simpa only [stoppingEnum, Finset.mem_singleton] using hb
        subst b
        refine ⟨by simp, by simp, ?_⟩
        intro hne
        exact (hne rfl).elim
      · intro hb
        have hnil : b = [] := hb.empty_iff.mpr rfl
        simp only [hnil, stoppingEnum, Finset.mem_singleton]
    | succ n =>
      rw [stoppingEnum]
      cases b with
      | nil =>
        constructor
        · intro hb
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
          obtain ⟨b, _, hfalse⟩ := Finset.mem_image.mp hi
          cases hfalse
        · intro hb
          have hzero := hb.empty_iff.mp rfl
          omega
      | cons j b =>
        constructor
        · intro hb
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
          obtain ⟨c, hc, hcons⟩ := Finset.mem_image.mp hi
          have hij : i = j := (List.cons.inj hcons).1
          have hcb : c = b := (List.cons.inj hcons).2
          subst i
          subst c
          exact (stopsAt_cons_iff n j b).2
            ((ih (n - j.val) (by omega) b).1 hc)
        · intro hb
          apply Finset.mem_biUnion.mpr
          refine ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ?_⟩
          exact ⟨b, (ih (n - j.val) (by omega) b).2
            ((stopsAt_cons_iff n j b).1 hb), rfl⟩

theorem stoppingWords_eq_stoppingEnum (q : ℕ) :
    stoppingWords q = stoppingEnum q := by
  ext b
  rw [mem_stoppingWords, mem_stoppingEnum]

/-- Whole geometry is converted to the proved literal boundary-DFA test
BEFORE any finite computation. -/
theorem safeWords_eq_boundary_filter (q : ℕ) :
    safeWords actualU q = (stoppingEnum q).filter
      (fun b => dfaRun ((word b).map Prod.snd) = emptyBoundaryId) := by
  classical
  ext b
  simp only [safeWords, Finset.mem_filter, mem_stoppingWords, mem_stoppingEnum,
    actualU, whole_planeCell_safe_iff_empty_boundary_dfa]

/-- The refined actual source seed likewise has an actual cut-ancestor DFA
test on the ENTIRE successor stopping code. -/
theorem sourceSeedWords_eq_boundary_filter (q : ℕ) :
    sourceSeedWords actualU q = (stoppingEnum (q + 1)).filter
      (fun b => dfaRun ((word (cutAncestor q b)).map Prod.snd) = emptyBoundaryId) := by
  classical
  ext b
  constructor
  · intro hb
    have href : b ∈ refinedWords (safeWords actualU q) (q + 1) := hb
    have hstop : StopsAt (q + 1) b :=
      (mem_stoppingWords (q + 1) b).1 (Finset.mem_filter.mp href).1
    have hseed : sourceSeed actualU q b :=
      (mem_sourceSeedWords_iff actualU q hstop).1 hb
    exact Finset.mem_filter.mpr ⟨(mem_stoppingEnum _ _).2 hstop,
      (whole_planeCell_safe_iff_empty_boundary_dfa (cutAncestor q b)).1 hseed⟩
  · intro hb
    obtain ⟨henum, hsafe⟩ := Finset.mem_filter.mp hb
    have hstop : StopsAt (q + 1) b := (mem_stoppingEnum _ _).1 henum
    have hseed : sourceSeed actualU q b :=
      (whole_planeCell_safe_iff_empty_boundary_dfa (cutAncestor q b)).2 hsafe
    exact (mem_sourceSeedWords_iff actualU q hstop).2 hseed

def I7Labels : Finset Blocks :=
  ([
    [0,0,0,0,0,0,0], -- 0000000
    [0,0,0,0,0,0,1], -- 00000010
    [0,0,0,0,0,0,3], -- 0000001110
    [0,0,0,0,0,1], -- 0000010
    [0,0,0,0,0,3], -- 000001110
    [0,0,0,0,1,0], -- 0000100
    [0,0,0,0,1,1], -- 00001010
    [0,0,0,0,1,3], -- 0000101110
    [0,0,0,0,3], -- 00001110
    [0,1,0,0,0,2], -- 010000110
    [0,1,0,0,0,3], -- 0100001110
    [0,1,0,1,2], -- 010010110
    [0,1,0,1,3], -- 0100101110
    [0,1,2,1], -- 01011010
    [0,2,1,2], -- 011010110
    [0,2,1,3], -- 0110101110
    [1,0,0,0,0,1], -- 10000010
    [1,0,0,0,0,3], -- 1000001110
    [1,0,0,0,2], -- 10000110
    [1,0,0,0,3], -- 100001110
    [2,0,0,0,2], -- 110000110
    [2,0,0,0,3], -- 1100001110
    [2,1,0,1], -- 11010010
    [2,1,2], -- 11010110
    [3,0,0,2], -- 111000110
    [3,0,0,3], -- 1110001110
    [3,1,2] -- 111010110
  ] : List Blocks).toFinset

def I8Labels : Finset Blocks :=
  ([
    [0,0,0,0,0,0,0,0], -- 00000000
    [0,0,0,0,0,0,0,1], -- 000000010
    [0,0,0,0,0,0,0,2], -- 0000000110
    [0,0,0,0,0,0,0,3], -- 00000001110
    [0,0,0,0,0,0,1], -- 00000010
    [0,0,0,0,0,0,3], -- 0000001110
    [0,0,0,0,0,1,0], -- 00000100
    [0,0,0,0,0,1,1], -- 000001010
    [0,0,0,0,0,1,2], -- 0000010110
    [0,0,0,0,0,1,3], -- 00000101110
    [0,0,0,0,0,3], -- 000001110
    [0,0,0,0,1,0,0], -- 00001000
    [0,0,0,0,1,0,1], -- 000010010
    [0,0,0,0,1,0,2], -- 0000100110
    [0,0,0,0,1,0,3], -- 00001001110
    [0,0,0,0,1,1], -- 00001010
    [0,0,0,0,1,3], -- 0000101110
    [0,0,0,0,2,1], -- 000011010
    [0,0,0,0,2,2], -- 0000110110
    [0,0,0,0,2,3], -- 00001101110
    [0,0,0,0,3], -- 00001110
    [0,0,0,3,0], -- 00011100
    [0,0,1,0,0,0,2], -- 0010000110
    [0,0,1,0,0,0,3], -- 00100001110
    [0,0,1,0,1,2], -- 0010010110
    [0,0,1,0,1,3], -- 00100101110
    [0,0,1,1,0,1], -- 001010010
    [0,0,1,1,0,2], -- 0010100110
    [0,0,1,1,0,3], -- 00101001110
    [0,0,1,2,1], -- 001011010
    [0,0,1,2,2], -- 0010110110
    [0,0,1,2,3], -- 00101101110
    [0,0,2,1,2], -- 0011010110
    [0,0,2,1,3], -- 00110101110
    [0,1,0,0,0,0,1], -- 010000010
    [0,1,0,0,0,0,3], -- 01000001110
    [0,1,0,0,0,2], -- 010000110
    [0,1,0,0,0,3], -- 0100001110
    [0,1,0,1,2], -- 010010110
    [0,1,0,1,3], -- 0100101110
    [0,1,2,1], -- 01011010
    [0,2,0,0,0,2], -- 0110000110
    [0,2,0,0,0,3], -- 01100001110
    [0,2,1,0,1], -- 011010010
    [0,2,1,2], -- 011010110
    [0,2,1,3], -- 0110101110
    [0,3,0,0,2], -- 0111000110
    [0,3,0,0,3], -- 01110001110
    [0,3,1,2], -- 0111010110
    [1,0,0,0,0,0,0], -- 10000000
    [1,0,0,0,0,0,1], -- 100000010
    [1,0,0,0,0,0,3], -- 10000001110
    [1,0,0,0,0,1], -- 10000010
    [1,0,0,0,0,3], -- 1000001110
    [1,0,0,0,1,0], -- 10000100
    [1,0,0,0,1,1], -- 100001010
    [1,0,0,0,1,3], -- 10000101110
    [1,0,0,0,2], -- 10000110
    [1,0,0,0,3], -- 100001110
    [1,0,1,1,0], -- 10010100
    [1,1,0,0,0,2], -- 1010000110
    [1,1,0,0,0,3], -- 10100001110
    [1,1,0,1,1], -- 101001010
    [1,1,0,1,2], -- 1010010110
    [1,1,0,1,3], -- 10100101110
    [1,1,2,1], -- 101011010
    [1,2,1,0], -- 10110100
    [1,2,1,2], -- 1011010110
    [1,2,1,3], -- 10110101110
    [2,0,0,0,0,1], -- 110000010
    [2,0,0,0,0,3], -- 11000001110
    [2,0,0,0,2], -- 110000110
    [2,0,0,0,3], -- 1100001110
    [2,1,0,1], -- 11010010
    [2,1,2], -- 11010110
    [3,0,0,0,1], -- 111000010
    [3,0,0,0,2], -- 1110000110
    [3,0,0,0,3], -- 11100001110
    [3,0,0,2], -- 111000110
    [3,0,0,3], -- 1110001110
    [3,1,0,1], -- 111010010
    [3,1,2] -- 111010110
  ] : List Blocks).toFinset

def R78Labels : Finset Blocks :=
  ([
    [0,0,0,0,0,0,0,0], -- 00000000
    [0,0,0,0,0,0,0,1], -- 000000010
    [0,0,0,0,0,0,0,2], -- 0000000110
    [0,0,0,0,0,0,0,3], -- 00000001110
    [0,0,0,0,0,0,1], -- 00000010
    [0,0,0,0,0,0,3], -- 0000001110
    [0,0,0,0,0,1,0], -- 00000100
    [0,0,0,0,0,1,1], -- 000001010
    [0,0,0,0,0,1,2], -- 0000010110
    [0,0,0,0,0,1,3], -- 00000101110
    [0,0,0,0,0,3], -- 000001110
    [0,0,0,0,1,0,0], -- 00001000
    [0,0,0,0,1,0,1], -- 000010010
    [0,0,0,0,1,0,2], -- 0000100110
    [0,0,0,0,1,0,3], -- 00001001110
    [0,0,0,0,1,1], -- 00001010
    [0,0,0,0,1,3], -- 0000101110
    [0,0,0,0,3], -- 00001110
    [0,1,0,0,0,2], -- 010000110
    [0,1,0,0,0,3], -- 0100001110
    [0,1,0,1,2], -- 010010110
    [0,1,0,1,3], -- 0100101110
    [0,1,2,1], -- 01011010
    [0,2,1,2], -- 011010110
    [0,2,1,3], -- 0110101110
    [1,0,0,0,0,1], -- 10000010
    [1,0,0,0,0,3], -- 1000001110
    [1,0,0,0,2], -- 10000110
    [1,0,0,0,3], -- 100001110
    [2,0,0,0,2], -- 110000110
    [2,0,0,0,3], -- 1100001110
    [2,1,0,1], -- 11010010
    [2,1,2], -- 11010110
    [3,0,0,2], -- 111000110
    [3,0,0,3], -- 1110001110
    [3,1,2] -- 111010110
  ] : List Blocks).toFinset


def helperD1 : Blocks := [0,0,0,0,2,1] -- 000011010
def helperD2 : Blocks := [0,0,0,3,0]   -- 00011100
def Q1Labels : Finset Blocks := insert helperD1 R78Labels
def Q2Labels : Finset Blocks := insert helperD2 R78Labels

/-- Exact membership in the actual whole-safe level-seven family. -/
theorem actual_I7_safeWords_exact : safeWords actualU 7 = I7Labels := by
  rw [safeWords_eq_boundary_filter]
  decide +kernel

/-- Exact membership in the actual whole-safe level-eight family. -/
theorem actual_I8_safeWords_exact : safeWords actualU 8 = I8Labels := by
  rw [safeWords_eq_boundary_filter]
  decide +kernel

/-- Exact refined source labels; not a new smaller approximation to I7. -/
theorem actual_R78_sourceSeedWords_exact : sourceSeedWords actualU 7 = R78Labels := by
  rw [sourceSeedWords_eq_boundary_filter]
  decide +kernel

theorem actual_small_core_label_counts :
    I7Labels.card = 27 ∧ I8Labels.card = 82 ∧ R78Labels.card = 36 ∧
      Q1Labels.card = 37 ∧ Q2Labels.card = 37 := by
  decide +kernel

theorem actual_Q_labels_subset_I8 : Q1Labels ⊆ I8Labels ∧ Q2Labels ⊆ I8Labels := by
  decide +kernel

theorem actual_I7_safeCore_exact : safeCore actualU 7 = selectedLayer I7Labels := by
  change selectedLayer (safeWords actualU 7) = selectedLayer I7Labels
  rw [actual_I7_safeWords_exact]

theorem actual_I8_safeCore_exact : safeCore actualU 8 = selectedLayer I8Labels := by
  change selectedLayer (safeWords actualU 8) = selectedLayer I8Labels
  rw [actual_I8_safeWords_exact]

/-- The 36-cell refined source is literally the same actual I7 set. -/
theorem actual_R78_selectedLayer_eq_I7 :
    selectedLayer R78Labels = safeCore actualU 7 := by
  classical
  rw [← actual_R78_sourceSeedWords_exact]
  change selectedLayer (refinedWords (safeWords actualU 7) 8) =
    selectedLayer (safeWords actualU 7)
  apply refined_cover_eq 7 8 (by omega) (safeWords actualU 7)
  intro b hb
  exact (Finset.mem_filter.mp hb).1

private theorem selectedLayer_insert_eq (b : Blocks) (A : Finset Blocks) :
    selectedLayer (insert b A) = selectedLayer A ∪ planeCell b := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hc with hcb | hcA
    · exact Or.inr (hcb ▸ hxc)
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨c, hcA, hxc⟩)
  · rintro (hx | hx)
    · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_insert_of_mem hc, hxc⟩
    · exact Set.mem_iUnion₂.mpr ⟨b, Finset.mem_insert_self _ _, hx⟩

theorem actual_Q1_selectedLayer_exact :
    selectedLayer Q1Labels = safeCore actualU 7 ∪ planeCell helperD1 := by
  rw [Q1Labels, selectedLayer_insert_eq, actual_R78_selectedLayer_eq_I7]

theorem actual_Q2_selectedLayer_exact :
    selectedLayer Q2Labels = safeCore actualU 7 ∪ planeCell helperD2 := by
  rw [Q2Labels, selectedLayer_insert_eq, actual_R78_selectedLayer_eq_I7]

theorem actual_Q1_subset_I8 :
    safeCore actualU 7 ∪ planeCell helperD1 ⊆ safeCore actualU 8 := by
  rw [← actual_Q1_selectedLayer_exact, actual_I8_safeCore_exact]
  exact selectedLayer_mono actual_Q_labels_subset_I8.1

theorem actual_Q2_subset_I8 :
    safeCore actualU 7 ∪ planeCell helperD2 ⊆ safeCore actualU 8 := by
  rw [← actual_Q2_selectedLayer_exact, actual_I8_safeCore_exact]
  exact selectedLayer_mono actual_Q_labels_subset_I8.2

/-- Both finite nonabelian target candidates lie wholly in the actual OPEN
tile interior.  This supplies no local ball or exterior conclusion. -/
theorem actual_Q_targets_whole_inside :
    safeCore actualU 7 ∪ planeCell helperD1 ⊆ actualU ∧
      safeCore actualU 7 ∪ planeCell helperD2 ⊆ actualU :=
  ⟨actual_Q1_subset_I8.trans (safeCore_subset actualU 8),
    actual_Q2_subset_I8.trans (safeCore_subset actualU 8)⟩

end RauzyN4.R148ActualSmallCoreLabels
