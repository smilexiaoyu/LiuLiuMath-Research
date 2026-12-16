import RauzyN4.R148ActualPrimitiveNewProfileEntrance
import RauzyN4.R148ActualGoodProfilePortGeometry

/-!
  Integer adapters identify every complete GP good-profile family in one
  simultaneous actual parent cut chart.  The adapter checks only literal
  complete words, exact integer offsets, lengths, colours and finite family
  equality.  It does not assume geometry or use an external Boolean premise.

  The generic whole-family lemma then upgrades that integer certificate to
  equality of the ENTIRE GP attachment with the symbolic canonical carrier.
  GP's already accepted actual good-profile path connectedness transfers
  through that same homeomorphism.  Precisely the two symbolic bad profile
  ids 187 and 195 are excluded from the good theorem.

  The final actual primitive-new consumer explicitly retains q >= 8 and
  returns path connectedness or the exact symbolic bad-profile carrier.
  No owner macro / bad attachment topology or small-q coverage is claimed.

  Static Lean 4.33.1 candidate.  Lean/lake/native/audit/lease NOT RUN.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualGoodSymbolicProfileBinding

open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine hiding Blocks
open R148ActualMacroPredecessorNormalization
open R148WholeCutFrameFinite R148WholeCutFrameData
open R148ActualGoodProfileTreeWitnessData R148ActualGoodProfileTreeWitness
open R148ActualGoodProfilePortGeometry R148ActualPrimitiveNewProfileEntrance
open R148ActualStoppingSourceSeed R148ActualAllQPredecessorCutAtlas

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 100000

/-- The canonical whole attachment of one symbolic finite cut profile. -/
def symbolicProfileAttachment (i : ProfileId) : Set stablePlane :=
  frameCarrier (childCutFrame (profileColour i).val) ∩
    frameUnion (profileOldFrames i)

private def completeCellCutFrame (p b : Blocks) : CutFrame :=
  ((word b).length - (word p).length, normalizedOffset (word p) (word b))

private def goodCutParent (k : GoodProfileId) : Blocks :=
  (goodCompleteCell (goodProfileCentre k)).dropLast

private def goodPrototypeFrameCertificate (k : GoodProfileId) : Prop :=
  goodCompleteCell (goodProfileCentre k) =
      goodCutParent k ++ [profileColour (goodProfileArchiveId k)] ∧
    (∀ j ∈ goodProfileOldCells k,
      (word (goodCutParent k)).length ≤ (word (goodCompleteCell j)).length) ∧
    ((goodProfileOldCells k).toFinset.image
      (fun j => completeCellCutFrame (goodCutParent k) (goodCompleteCell j))) =
      profileOldFrames (goodProfileArchiveId k)

private instance goodPrototypeFrameCertificate_decidable (k : GoodProfileId) :
    Decidable (goodPrototypeFrameCertificate k) := by
  unfold goodPrototypeFrameCertificate
  infer_instance

/-! Only this missing GP-to-symbolic integer adapter is checked here.
The GI 900/1116 endpoint enumeration is imported and is not repeated. -/

private theorem good_prototype_frame_block_0000 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 0 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0008 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 1 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0016 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 2 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0024 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 3 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0032 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 4 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0040 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 5 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0048 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 6 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0056 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 7 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0064 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 8 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0072 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 9 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0080 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 10 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0088 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 11 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0096 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 12 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0104 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 13 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0112 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 14 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0120 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 15 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0128 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 16 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0136 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 17 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0144 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 18 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0152 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 19 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0160 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 20 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0168 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 21 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0176 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 22 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0184 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 23 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block_0192 :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate (⟨8 * 24 + r.val, by omega⟩ : GoodProfileId) := by
  decide +kernel

private theorem good_prototype_frame_block (j : Fin 25) :
    ∀ r : Fin 8,
      goodPrototypeFrameCertificate
        (⟨8 * j.val + r.val, by omega⟩ : GoodProfileId) := by
  fin_cases j
  · exact good_prototype_frame_block_0000
  · exact good_prototype_frame_block_0008
  · exact good_prototype_frame_block_0016
  · exact good_prototype_frame_block_0024
  · exact good_prototype_frame_block_0032
  · exact good_prototype_frame_block_0040
  · exact good_prototype_frame_block_0048
  · exact good_prototype_frame_block_0056
  · exact good_prototype_frame_block_0064
  · exact good_prototype_frame_block_0072
  · exact good_prototype_frame_block_0080
  · exact good_prototype_frame_block_0088
  · exact good_prototype_frame_block_0096
  · exact good_prototype_frame_block_0104
  · exact good_prototype_frame_block_0112
  · exact good_prototype_frame_block_0120
  · exact good_prototype_frame_block_0128
  · exact good_prototype_frame_block_0136
  · exact good_prototype_frame_block_0144
  · exact good_prototype_frame_block_0152
  · exact good_prototype_frame_block_0160
  · exact good_prototype_frame_block_0168
  · exact good_prototype_frame_block_0176
  · exact good_prototype_frame_block_0184
  · exact good_prototype_frame_block_0192

private theorem good_prototype_frame_certificate (k : GoodProfileId) :
    goodPrototypeFrameCertificate k := by
  let j : Fin 25 := ⟨k.val / 8, by omega⟩
  let r : Fin 8 := ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩
  have hindex : (⟨8 * j.val + r.val, by omega⟩ : GoodProfileId) = k := by
    apply Fin.ext
    dsimp [j, r]
    omega
  rw [← hindex]
  exact good_prototype_frame_block j r

private theorem nonbad_profile_has_good_prototype :
    ∀ i : ProfileId, i ≠ (187 : ProfileId) → i ≠ (195 : ProfileId) →
      ∃ k : GoodProfileId, goodProfileArchiveId k = i := by
  decide +kernel

/-- One common chart identifies a finite family of entire actual cells.
No pairwise coordinate change or contact assumption is used. -/
private theorem whole_finite_cell_family_eq_common_frame_image
    {ι : Type*} [DecidableEq ι]
    (p : Blocks) (s : Finset ι) (b : ι → Blocks)
    (hlen : ∀ j ∈ s, (word p).length ≤ (word (b j)).length) :
    (⋃ j ∈ s, planeCell (b j)) =
      wordHomeomorph (word p) ''
        frameUnion (s.image (fun j => completeCellCutFrame p (b j))) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
    rw [planeCell_eq_normalized_image p (b j) (hlen j hj)] at hxj
    obtain ⟨y, hy, hxy⟩ := hxj
    have hyFrame : y ∈ frameCarrier (completeCellCutFrame p (b j)) := hy
    exact ⟨y,
      ⟨completeCellCutFrame p (b j), Finset.mem_image.mpr ⟨j, hj, rfl⟩,
        hyFrame⟩, hxy⟩
  · rintro ⟨y, ⟨f, hf, hy⟩, rfl⟩
    obtain ⟨j, hj, hframe⟩ := Finset.mem_image.mp hf
    apply Set.mem_iUnion₂.mpr
    refine ⟨j, hj, ?_⟩
    rw [planeCell_eq_normalized_image p (b j) (hlen j hj)]
    refine ⟨y, ?_, rfl⟩
    change y ∈ frameCarrier (completeCellCutFrame p (b j))
    rw [hframe]
    exact hy

private theorem singleton_cell_eq_child_frame (c : Coloured.Colour) :
    planeCell ([c] : Blocks) = frameCarrier (childCutFrame c.val) := by
  have hmap (x : stablePlane) :
      wordHomeomorph (word ([c] : Blocks)) x =
        normalFormHomeomorph (c.val + 1) (wordShift (returnWord c.val)) x := by
    apply Subtype.ext
    rw [wordHomeomorph_formula, normalFormHomeomorph_val]
    simp only [word, List.append_nil, returnWord_length]
  rw [planeCell_eq_homeomorph_image]
  change wordHomeomorph (word ([c] : Blocks)) '' planeTranslate 0 =
    normalFormHomeomorph (c.val + 1) (wordShift (returnWord c.val)) ''
      planeTranslate 0
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (hmap y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, hmap y⟩

private theorem homeomorph_image_inter (e : stablePlane ≃ₜ stablePlane)
    (A B : Set stablePlane) : e '' (A ∩ B) = e '' A ∩ e '' B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩
  · rintro ⟨⟨y, hy, hey⟩, ⟨z, hz, hez⟩⟩
    have hzy : z = y := e.injective (hez.trans hey.symm)
    exact ⟨y, ⟨hy, hzy ▸ hz⟩, hey⟩

/-- Every GP good prototype's entire actual full-word attachment is exactly
its symbolic whole profile in the chart of its actual centre's cut parent. -/
theorem good_full_word_attachment_eq_symbolic_profile (k : GoodProfileId) :
    goodProfileAttachment k =
      wordHomeomorph
        (word ((goodCompleteCell (goodProfileCentre k)).dropLast)) ''
        symbolicProfileAttachment (goodProfileArchiveId k) := by
  obtain ⟨hcentre, hlengths, hframes⟩ := good_prototype_frame_certificate k
  have hnew : goodProfileNewSupport k =
      wordHomeomorph (word (goodCutParent k)) ''
        frameCarrier (childCutFrame (profileColour (goodProfileArchiveId k)).val) := by
    unfold goodProfileNewSupport
    rw [hcentre, planeCell_append, singleton_cell_eq_child_frame]
  have hold : goodProfileOldSupport k =
      wordHomeomorph (word (goodCutParent k)) ''
        frameUnion (profileOldFrames (goodProfileArchiveId k)) := by
    have hfamily := whole_finite_cell_family_eq_common_frame_image
      (goodCutParent k) (goodProfileOldCells k).toFinset goodCompleteCell
      (by
        intro j hj
        exact hlengths j (by simpa using hj))
    rw [hframes] at hfamily
    simpa only [goodProfileOldSupport, List.mem_toFinset] using hfamily
  change goodProfileNewSupport k ∩ goodProfileOldSupport k = _
  rw [hnew, hold]
  exact (homeomorph_image_inter (wordHomeomorph (word (goodCutParent k)))
    (frameCarrier (childCutFrame (profileColour (goodProfileArchiveId k)).val))
    (frameUnion (profileOldFrames (goodProfileArchiveId k)))).symm

/-- GP's accepted actual complete good attachment proves path connectedness
of every symbolic canonical profile except the two genuine bad profiles. -/
theorem symbolic_profile_attachment_isPathConnected
    (i : ProfileId) (h187 : i ≠ (187 : ProfileId)) (h195 : i ≠ (195 : ProfileId)) :
    IsPathConnected (symbolicProfileAttachment i) := by
  obtain ⟨k, hk⟩ := nonbad_profile_has_good_prototype i h187 h195
  have hpc := good_profile_attachment_isPathConnected k
  rw [good_full_word_attachment_eq_symbolic_profile k] at hpc
  have hcanonical :=
    (wordHomeomorph
      (word ((goodCompleteCell (goodProfileCentre k)).dropLast))).isPathConnected_image.mp hpc
  simpa only [hk] using hcanonical

/-- In the actual saturation range, every primitive-new ordinary attachment
is path connected or has exactly one of the two symbolic bad whole carriers.
No ordinary good-PC hypothesis or finite classifier is supplied by the caller. -/
theorem actual_primitive_new_ordinary_attachment_pc_or_bad_profile
    (q : ℕ) (a : Blocks) (hq : 8 ≤ q)
    (hnew : primitiveNew (interior (planeTranslate 0)) q a) :
    IsPathConnected (planeCell a ∩ actualOrdinaryPredecessorUnionAt q a) ∨
      ∃ p : Blocks, ∃ c : Coloured.Colour, ∃ i : ProfileId,
        (i = (187 : ProfileId) ∨ i = (195 : ProfileId)) ∧
        (word p).length = q ∧ a = p ++ [c] ∧ c = profileColour i ∧
        planeCell a ∩ actualOrdinaryPredecessorUnionAt q a =
          wordHomeomorph (word p) '' symbolicProfileAttachment i := by
  obtain ⟨p, c, i, hp, ha, hcolour, hwhole⟩ :=
    actual_primitive_new_attachment_has_symbolic_profile q a hq hnew
  by_cases h187 : i = (187 : ProfileId)
  · exact Or.inr ⟨p, c, i, Or.inl h187, hp, ha, hcolour, hwhole⟩
  · by_cases h195 : i = (195 : ProfileId)
    · exact Or.inr ⟨p, c, i, Or.inr h195, hp, ha, hcolour, hwhole⟩
    · apply Or.inl
      rw [hwhole]
      exact (wordHomeomorph (word p)).isPathConnected_image.mpr
        (symbolic_profile_attachment_isPathConnected i h187 h195)

end RauzyN4.R148ActualGoodSymbolicProfileBinding
