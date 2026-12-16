import RauzyN4.OriginalStoppingCellStars
import RauzyN4.R148ActualCofinalStoppingCores
import RauzyN4.R148CompoundPointedConsistency
import RauzyN4.HereditaryNonseparation

/-!
Actual complete stopping-layer non-invasion and the all-source HIT identity.

UNVERIFIED staging candidate: this author has not run Lean or a build.

The first-return contacts are the six literal colour-pair parents.  Their
complete recurrences reduce, in finitely many steps, to affine images or
subsets of original root contacts.  The root contacts have empty interior
in the actual stable plane by original lattice-translate non-overlap.
No disk recognition, measure certificate, selected address, or new
non-overlap assumption is used.
-/

noncomputable section
open Set Filter Topology
open scoped Classical

namespace RauzyN4.R148ActualStoppingLayerHit
open OriginalStopping
open Coloured.Common

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The unchanged ambient stable-plane realization of an original set. -/
def planeSlice (A : Set R4) : Set stablePlane := Subtype.val ⁻¹' A

/-- The genuine ambient affine branch, rather than a chosen subspace map. -/
def planeBranchHomeomorph (l : Z4) : stablePlane ≃ₜ stablePlane :=
  stableAction.trans (planeVectorTranslation ⟨proj l, total_P _⟩)

@[simp] theorem planeBranchHomeomorph_val (l : Z4) (x : stablePlane) :
    (planeBranchHomeomorph l x : R4) = branchAffine l (x : R4) := rfl

theorem planeSlice_branch_image (l : Z4) (A : Set R4) (hA : A ⊆ stablePlane) :
    planeSlice (branchAffine l '' A) =
      planeBranchHomeomorph l '' planeSlice A := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨⟨y, hA hy⟩, hy, ?_⟩
    exact Subtype.ext he
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y : R4), hy, rfl⟩

private theorem branch_image_interior_empty (l : Z4) (A : Set R4)
    (hA : A ⊆ stablePlane) (hE : interior (planeSlice A) = ∅) :
    interior (planeSlice (branchAffine l '' A)) = ∅ := by
  rw [planeSlice_branch_image l A hA,
    ← (planeBranchHomeomorph l).image_interior, hE, Set.image_empty]

private theorem affineWord_image_interior_empty (L : List Z4) (A : Set R4)
    (hA : A ⊆ stablePlane) (hE : interior (planeSlice A) = ∅) :
    interior (planeSlice (R148AffineRootMemberBoundary.affineWord L '' A)) = ∅ := by
  induction L with
  | nil => simpa only [R148AffineRootMemberBoundary.affineWord, Set.image_id'] using hE
  | cons l L ih =>
    have hP : R148AffineRootMemberBoundary.affineWord L '' A ⊆ stablePlane := by
      rintro x ⟨y, hy, rfl⟩
      exact R148AffineRootMemberBoundary.affineWord_mem_plane L (hA hy)
    have he : R148AffineRootMemberBoundary.affineWord (l :: L) '' A =
        branchAffine l '' (R148AffineRootMemberBoundary.affineWord L '' A) := by
      rw [Set.image_image]
      rfl
    rw [he]
    exact branch_image_interior_empty l _ hP ih

private theorem finite_union_interior_empty {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → Set X)
    (hC : ∀ i ∈ s, IsClosed (f i)) (hE : ∀ i ∈ s, interior (f i) = ∅) :
    interior (⋃ i ∈ s, f i) = ∅ := by
  classical
  revert hC hE
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert i s hi ih =>
    intro hC hE
    have he : (⋃ j ∈ insert i s, f j) = f i ∪ ⋃ j ∈ s, f j := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      aesop
    have hEs : interior (⋃ j ∈ s, f j) = ∅ :=
      ih (fun j hj => hC j (Finset.mem_insert_of_mem hj))
        (fun j hj => hE j (Finset.mem_insert_of_mem hj))
    rw [he, interior_union_isClosed_of_interior_empty
      (hC i (Finset.mem_insert_self i s)) hEs]
    exact hE i (Finset.mem_insert_self i s)

/-- All thirty-eight complete contact parents have empty ambient interior.
The actual finite recurrences include every infinite tail and finite exit. -/
theorem all_parent_plane_interiors_empty (p : OccurrenceData.ParentId) :
    interior (planeSlice (Parents.K p)) = ∅ := by
  have hroot (r : Fin 12) : interior (planeSlice (rootContact r)) = ∅ :=
    planeRoot_interior_empty r
  have hm (i : R148AffineRootMemberBoundary.RootMemberId) :
      interior (planeSlice (Parents.K (R148AffineRootMemberBoundary.memberParent i))) = ∅ := by
    rw [R148AffineRootMemberBoundary.member_full_image]
    exact affineWord_image_interior_empty _ _
      (R148AffineRootMemberBoundary.rootContact_subset_plane _) (hroot _)
  have sub (p : OccurrenceData.ParentId) (r : Fin 12)
      (h : Parents.K p ⊆ rootContact r) :
      interior (planeSlice (Parents.K p)) = ∅ := by
    apply Set.eq_empty_of_subset_empty
    have hs : planeSlice (Parents.K p) ⊆ planeSlice (rootContact r) := fun _ hx => h hx
    have hi := interior_mono hs
    rwa [hroot r] at hi
  have step (p : OccurrenceData.ParentId)
      (h : ∀ j : Fin 5, interior (planeSlice (Parents.K (ParentData.childParent p j))) = ∅) :
      interior (planeSlice (Parents.K p)) = ∅ := by
    have hP (j : Fin 5) :
        interior (planeSlice (Parents.piece p j)) = ∅ :=
      branch_image_interior_empty _ _ (Parents.K_plane _) (h j)
    have hC (j : Fin 5) : IsClosed (planeSlice (Parents.piece p j)) :=
      (((Parents.K_compact _).image (continuous_branchAffine _)).isClosed).preimage
        continuous_subtype_val
    have hU := finite_union_interior_empty (Finset.univ : Finset (Fin 5))
      (fun j => planeSlice (Parents.piece p j)) (fun j _ => hC j) (fun j _ => hP j)
    have he : planeSlice (Parents.K p) = ⋃ j : Fin 5, planeSlice (Parents.piece p j) := by
      rw [Parents.K_equation]
      exact Set.preimage_iUnion
    rw [he]
    simpa only [Finset.mem_univ, Set.iUnion_true] using hU
  have h6 : interior (planeSlice (Parents.K 6)) = ∅ := hm 0
  have h7 : interior (planeSlice (Parents.K 7)) = ∅ :=
    sub 7 6 R148CompoundPointedConsistency.K7_subset_root6
  have h10 : interior (planeSlice (Parents.K 10)) = ∅ := hm 1
  have h13 : interior (planeSlice (Parents.K 13)) = ∅ := hm 2
  have h15 : interior (planeSlice (Parents.K 15)) = ∅ := by
    have he : Parents.K 15 = H '' rootContact 11 := by
      have h := Parents.directCore_image 3
      have hr : coreSet 9 = rootContact 11 := Noncut.baseCore_eq_root 5
      change Parents.K 15 = H '' coreSet 9 at h
      rwa [hr] at h
    have hz : branchAffine (0 : Z4) = H := by
      funext x
      simp only [branchAffine, proj_zero, zero_add]
    rw [he, ← hz]
    exact branch_image_interior_empty 0 _
      (R148AffineRootMemberBoundary.rootContact_subset_plane 11) (hroot 11)
  have h19 : interior (planeSlice (Parents.K 19)) = ∅ := hm 3
  have h22 : interior (planeSlice (Parents.K 22)) = ∅ := hm 4
  have h25 : interior (planeSlice (Parents.K 25)) = ∅ := hm 5
  have h27 : interior (planeSlice (Parents.K 27)) = ∅ := hm 6
  have h30 : interior (planeSlice (Parents.K 30)) = ∅ := hm 7
  have h31 : interior (planeSlice (Parents.K 31)) = ∅ := hm 8
  have h32 : interior (planeSlice (Parents.K 32)) = ∅ :=
    sub 32 10 R148CompoundPointedConsistency.K32_subset_root10
  have h34 : interior (planeSlice (Parents.K 34)) = ∅ := hm 9
  have h35 : interior (planeSlice (Parents.K 35)) = ∅ :=
    sub 35 6 R148CompoundPointedConsistency.K35_subset_root6
  have h36 : interior (planeSlice (Parents.K 36)) = ∅ :=
    sub 36 8 R148CompoundPointedConsistency.K36_subset_root8
  have h37 : interior (planeSlice (Parents.K 37)) = ∅ :=
    sub 37 11 R148CompoundPointedConsistency.K37_subset_root11
  have h23 := step 23 (by intro j; fin_cases j <;> first | exact h25 | exact h32)
  have h11 := step 11 (by intro j; fin_cases j <;> exact h23)
  have h20 := step 20 (by intro j; fin_cases j <;> exact h11)
  have h3 := step 3 (by intro j; fin_cases j <;>
    first | exact h6 | exact h7 | exact h19 | exact h20 | exact h35)
  have h0 := step 0 (by intro j; fin_cases j <;> exact h3)
  have h16 := step 16 (by intro j; fin_cases j <;> exact h0)
  have h28 := step 28 (by intro j; fin_cases j <;> exact h16)
  have h24 := step 24 (by intro j; fin_cases j <;> exact h22)
  have h12 := step 12 (by intro j; fin_cases j <;> exact h24)
  have h26 := step 26 (by intro j; fin_cases j <;> exact h10)
  have h33 := step 33 (by intro j; fin_cases j <;> first | exact h11 | exact h30)
  have h14 := step 14 (by intro j; fin_cases j <;> first | exact h26 | exact h33)
  have h8 := step 8 (by intro j; fin_cases j <;>
    first | exact h13 | exact h14 | exact h31 | exact h36)
  have h4 := step 4 (by intro j; fin_cases j <;> exact h8)
  have h18 := step 18 (by intro j; fin_cases j <;> exact h6)
  have h1 := step 1 (by intro j; fin_cases j <;> first | exact h4 | exact h18)
  have h17 := step 17 (by intro j; fin_cases j <;> exact h1)
  have h21 := step 21 (by intro j; fin_cases j <;> exact h13)
  have h9 := step 9 (by intro j; fin_cases j <;> exact h15)
  have h5 := step 5 (by intro j; fin_cases j <;> first | exact h9 | exact h21)
  have h29 := step 29 (by intro j; fin_cases j <;> exact h19)
  have h2 := step 2 (by intro j; fin_cases j <;> first | exact h5 | exact h29)
  fin_cases p <;> first
    | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11
    | exact h12 | exact h13 | exact h14 | exact h15 | exact h16 | exact h17
    | exact h18 | exact h19 | exact h20 | exact h21 | exact h22 | exact h23
    | exact h24 | exact h25 | exact h26 | exact h27 | exact h28 | exact h29
    | exact h30 | exact h31 | exact h32 | exact h33 | exact h34 | exact h35
    | exact h36 | exact h37

theorem all_parent_plane_contacts_nowhereDense (p : OccurrenceData.ParentId) :
    IsNowhereDense (planeSlice (Parents.K p)) := by
  apply (((Parents.K_compact p).isClosed).preimage continuous_subtype_val).isNowhereDense_iff.mpr
  exact all_parent_plane_interiors_empty p

private theorem zero_shift_colour_pair_eq (p : OccurrenceData.ParentId)
    (i j : Coloured.Colour)
    (hc : Data.config (OccurrenceData.parentId p) = [(i,0),(j,0)]) :
    planeSlice (Coloured.tile i) ∩ planeSlice (Coloured.tile j) =
      planeSlice (Parents.K p) := by
  ext x
  change ((x : R4) ∈ Coloured.tile i ∧ (x : R4) ∈ Coloured.tile j) ↔
    (x : R4) ∈ realize (Data.config (OccurrenceData.parentId p))
  rw [hc]
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨x.property, ?_⟩
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simpa only [proj_zero, sub_zero] using hi
    · simpa only [proj_zero, sub_zero] using hj
  · intro hx
    exact ⟨by simpa only [proj_zero, sub_zero] using hx.2 (i,0) (by simp),
      by simpa only [proj_zero, sub_zero] using hx.2 (j,0) (by simp)⟩

theorem distinct_first_return_contact_interior_empty
    (i j : Coloured.Colour) (hne : i ≠ j) :
    interior (planeSlice (Coloured.tile i) ∩ planeSlice (Coloured.tile j)) = ∅ := by
  have pair (p : OccurrenceData.ParentId) (i j : Coloured.Colour)
      (h : Data.config (OccurrenceData.parentId p) = [(i,0),(j,0)]) :
      interior (planeSlice (Coloured.tile i) ∩ planeSlice (Coloured.tile j)) = ∅ := by
    rw [zero_shift_colour_pair_eq p i j h]
    exact all_parent_plane_interiors_empty p
  have h01 := pair 0 0 1 (by decide +kernel)
  have h02 := pair 1 0 2 (by decide +kernel)
  have h03 := pair 2 0 3 (by decide +kernel)
  have h12 := pair 16 1 2 (by decide +kernel)
  have h13 := pair 17 1 3 (by decide +kernel)
  have h23 := pair 28 2 3 (by decide +kernel)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hne rfl).elim
    | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | (rw [Set.inter_comm]; exact h01)
    | (rw [Set.inter_comm]; exact h02)
    | (rw [Set.inter_comm]; exact h03)
    | (rw [Set.inter_comm]; exact h12)
    | (rw [Set.inter_comm]; exact h13)
    | (rw [Set.inter_comm]; exact h23)

theorem planeCell_singleton_eq_colour (i : Coloured.Colour) :
    planeCell [i] = planeSlice (Coloured.tile i) := by
  ext x
  change (x : R4) ∈ cylinder [i] ↔ (x : R4) ∈ Coloured.tile i
  rw [Coloured.tile_codes]
  change (∃ d : Digits, Admissible (prefixRight (word [i]) d) ∧
    originalCode (prefixRight (word [i]) d) = (x : R4)) ↔ _
  simp only [word, List.append_nil, prefixRight_returnWord]
  constructor
  · rintro ⟨d, hd, he⟩
    have ht : Admissible d :=
      (word_admissible_iff [i] d).mp (by
        simpa only [word, List.append_nil, prefixRight_returnWord] using hd)
    exact ⟨d, ht, he⟩
  · rintro ⟨d, hd, he⟩
    exact ⟨d, Coloured.prefix_admissible i hd, he⟩

/-- Complete first-return cells, rather than the overlapping binary pieces. -/
theorem first_return_cell_interiors_disjoint (i j : Coloured.Colour) (hne : i ≠ j) :
    Disjoint (interior (planeCell [i])) (interior (planeCell [j])) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter,
    planeCell_singleton_eq_colour, planeCell_singleton_eq_colour]
  exact distinct_first_return_contact_interior_empty i j hne

private theorem wordHomeomorph_append_apply (a b : PairWord) (x : stablePlane) :
    AffineCylinderInteriors.wordHomeomorph (a ++ b) x =
      AffineCylinderInteriors.wordHomeomorph a
        (AffineCylinderInteriors.wordHomeomorph b x) := by
  induction a with
  | nil => rfl
  | cons d a ih =>
    simp only [List.cons_append, AffineCylinderInteriors.wordHomeomorph,
      Homeomorph.trans_apply, ih]

theorem planeCell_cons_image (i : Coloured.Colour) (b : Blocks) :
    planeCell (i :: b) = AffineCylinderInteriors.wordHomeomorph (returnWord i.val) ''
      planeCell b := by
  rw [planeCell_eq_homeomorph_image, planeCell_eq_homeomorph_image, word,
    Set.image_image]
  congr 1
  funext x
  exact wordHomeomorph_append_apply _ _ x

private theorem planeCell_cons_subset (i : Coloured.Colour) (b : Blocks) :
    planeCell (i :: b) ⊆ planeCell [i] := by
  simpa only [List.singleton_append] using
    R148ActualCofinalStoppingCores.planeCell_append_subset [i] b

private theorem stopsAt_tail {q : ℕ} {i : Coloured.Colour} {b : Blocks}
    (h : StopsAt q (i :: b)) (hb : b ≠ []) :
    StopsAt (q - (i.val+1)) b := by
  have hprev := h.previous_lt (by simp)
  rw [List.dropLast_cons_of_ne_nil hb, word_length_cons] at hprev
  have hpos : i.val+1 < q := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hlower := h.length_lower
    rw [word_length_cons] at hlower
    omega
  · constructor
    · intro hnil
      exact (hb hnil).elim
    · intro hz
      omega
  · intro _
    omega

/-- Distinct words in the same COMPLETE stopping layer have disjoint
relative interiors, even though their word lengths can differ. -/
theorem stopping_layer_interiors_disjoint (q : ℕ) (b c : Blocks)
    (hb : b ∈ stoppingWords q) (hc : c ∈ stoppingWords q) (hne : b ≠ c) :
    Disjoint (interior (planeCell b)) (interior (planeCell c)) := by
  have main : ∀ n : ℕ, ∀ b c : Blocks,
      StopsAt n b → StopsAt n c → b ≠ c →
        Disjoint (interior (planeCell b)) (interior (planeCell c)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h q ih =>
      intro b c hSb hSc hne
      cases b with
      | nil =>
        have hq := hSb.empty_iff.mp rfl
        exact (hne (hSc.empty_iff.mpr hq).symm).elim
      | cons i b =>
        cases c with
        | nil =>
          have hq := hSc.empty_iff.mp rfl
          exact (hne (hSb.empty_iff.mpr hq)).elim
        | cons j c =>
          by_cases hij : i = j
          · subst j
            by_cases hb0 : b = []
            · subst b
              by_cases hc0 : c = []
              · exact (hne (by rw [hc0])).elim
              · have hprev := hSc.previous_lt (by simp)
                rw [List.dropLast_cons_of_ne_nil hc0, word_length_cons] at hprev
                have hlower := hSb.length_lower
                simp only [word_length_cons, word_nil, List.length_nil, Nat.add_zero] at hlower
                omega
            · by_cases hc0 : c = []
              · subst c
                have hprev := hSb.previous_lt (by simp)
                rw [List.dropLast_cons_of_ne_nil hb0, word_length_cons] at hprev
                have hlower := hSc.length_lower
                simp only [word_length_cons, word_nil, List.length_nil, Nat.add_zero] at hlower
                omega
              · have hprev := hSb.previous_lt (by simp)
                rw [List.dropLast_cons_of_ne_nil hb0, word_length_cons] at hprev
                have hsmaller : q - (i.val+1) < q := by omega
                have hbc : b ≠ c := fun he => hne (congrArg (List.cons i) he)
                have hdis := ih (q - (i.val+1)) hsmaller b c
                  (stopsAt_tail hSb hb0) (stopsAt_tail hSc hc0) hbc
                rw [planeCell_cons_image, planeCell_cons_image,
                  ← (AffineCylinderInteriors.wordHomeomorph (returnWord i.val)).image_interior,
                  ← (AffineCylinderInteriors.wordHomeomorph (returnWord i.val)).image_interior]
                exact (Set.disjoint_image_iff
                  (AffineCylinderInteriors.wordHomeomorph (returnWord i.val)).injective).mpr hdis
          · exact (first_return_cell_interiors_disjoint i j hij).mono
              (interior_mono (planeCell_cons_subset i b))
              (interior_mono (planeCell_cons_subset j c))
  exact main q b c ((mem_stoppingWords q b).mp hb)
    ((mem_stoppingWords q c).mp hc) hne

/-- The stronger non-invasion statement uses the WHOLE other closed cell. -/
theorem stopping_layer_non_invasion (q : ℕ) (b c : Blocks)
    (hb : b ∈ stoppingWords q) (hc : c ∈ stoppingWords q) (hne : b ≠ c) :
    Disjoint (interior (planeCell b)) (planeCell c) := by
  have h := (stopping_layer_interiors_disjoint q b c hb hc hne).closure_right isOpen_interior
  rwa [planeCell_regular_closed c] at h

/-- The literal finite union of the selected complete words. -/
def selectedLayer (A : Finset Blocks) : Set stablePlane := ⋃ b ∈ A, planeCell b

theorem selectedLayer_subset_tile (q : ℕ) (A : Finset Blocks)
    (hA : A ⊆ stoppingWords q) : selectedLayer A ⊆ planeTranslate 0 := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
  rw [stopping_layer_plane_cover q]
  exact Set.mem_iUnion₂.mpr ⟨b, hA hb, hxb⟩

theorem all_hits_selected_of_mem_interior (q : ℕ) (A : Finset Blocks)
    (hA : A ⊆ stoppingWords q) (y : stablePlane)
    (hy : y ∈ interior (selectedLayer A)) :
    ∀ b ∈ stoppingWords q, y ∈ planeCell b → b ∈ A := by
  intro b hb hyb
  by_contra hbA
  have hcl : y ∈ closure (interior (planeCell b)) := by
    rwa [planeCell_regular_closed b]
  obtain ⟨z, hzU, hzB⟩ :=
    mem_closure_iff.mp hcl (interior (selectedLayer A)) isOpen_interior hy
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (interior_subset hzU)
  have hba : b ≠ a := by
    intro he
    exact hbA (he.symm ▸ ha)
  exact Set.disjoint_left.mp (stopping_layer_non_invasion q b a hb (hA ha) hba) hzB hza

theorem mem_interior_of_all_hits_selected (q : ℕ) (A : Finset Blocks)
    (y : stablePlane) (hy : y ∈ interior (planeTranslate 0))
    (hall : ∀ b ∈ stoppingWords q, y ∈ planeCell b → b ∈ A) :
    y ∈ interior (selectedLayer A) := by
  obtain ⟨δ, hδ, hnear⟩ := stopping_layer_all_sources_near_point q y
  have hN : planeTranslate 0 ∩ Metric.ball y δ ∈ 𝓝 y :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp hy) (Metric.ball_mem_nhds y hδ)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset hN
  rintro z ⟨hzT, hzδ⟩
  rw [stopping_layer_plane_cover q] at hzT
  obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.mp hzT
  exact Set.mem_iUnion₂.mpr ⟨b, hall b hb (hnear z hzδ b hb hzb), hzb⟩

/-- HIT for arbitrary finite selections of the SAME COMPLETE stopping layer.
Every source containing y, including every boundary alias, is required. -/
theorem stopping_layer_hit_iff (q : ℕ) (A : Finset Blocks)
    (hA : A ⊆ stoppingWords q) (y : stablePlane)
    (hy : y ∈ interior (planeTranslate 0)) :
    y ∈ interior (⋃ b ∈ A, planeCell b) ↔
      ∀ b ∈ stoppingWords q, y ∈ planeCell b → b ∈ A := by
  exact ⟨all_hits_selected_of_mem_interior q A hA y,
    mem_interior_of_all_hits_selected q A y hy⟩

theorem stopping_layer_hitStar_iff (q : ℕ) (A : Finset Blocks)
    (hA : A ⊆ stoppingWords q) (y : stablePlane)
    (hy : y ∈ interior (planeTranslate 0)) :
    y ∈ interior (selectedLayer A) ↔ hitStar q y ⊆ A := by
  change y ∈ interior (⋃ b ∈ A, planeCell b) ↔ hitStar q y ⊆ A
  rw [stopping_layer_hit_iff q A hA y hy]
  constructor
  · intro h b hb
    obtain ⟨hb, hyb⟩ := (mem_hitStar q y b).mp hb
    exact h b hb hyb
  · intro h b hb hyb
    exact h ((mem_hitStar q y b).mpr ⟨hb, hyb⟩)

end RauzyN4.R148ActualStoppingLayerHit
