import RauzyN4.R148ActualStoppingPairAdmissionBridge
import RauzyN4.R148MacroReturnContactModels
import RauzyN4.ParentContinua
import RauzyN4.TilePaths
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas

/-!
UNCOMPILED_SPECIALIST_CANDIDATE

Compact local path connectedness of all 19 equal-depth and 28 mixed whole
stopping-pair models. The carriers are the literal normalized intersections
defined by R148ActualStoppingPairAdmissionBridge. Every original infinite
suffix is retained. The finite binding below uses the actual native carry,
rank, singleton, and Common.config declarations, not a graph topology or
the truth of a JSON field.

Only the 38 already proved whole coloured parents and the already proved
finite contacts are used for nonzero pairs. The zero-carry model is the
whole original tile; its LPC proof uses the existing complete shrinking
cylinder covers. No recursive-pair LPC, open-port statement, ANR, SC, or
caller classifier is assumed. Native compilation belongs to the root.
-/

noncomputable section
open Set Filter Topology

namespace RauzyN4.R148AllStoppingPairModelsLPC

open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingPairAdmissionBridge
open R148ActualMacroPredecessorNormalization
open R148ActualRecursivePortRootIdentifications
open R148FullReturnContactNormalization R148MacroReturnContactModels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

/-! A finite union of whole compact subspaces has the quotient topology
from their finite disjoint union. Intersection-connectedness is unnecessary. -/
private theorem finite_compact_union_locallyPathConnected
    {X : Type*} {ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (C : ι → Set X) (hc : ∀ i, IsCompact (C i))
    (hl : ∀ i, LocallyPathConnectedSpace ↥(C i)) :
    LocallyPathConnectedSpace ↥(⋃ i, C i) := by
  classical
  letI : ∀ i, CompactSpace ↥(C i) :=
    fun i => isCompact_iff_compactSpace.mp (hc i)
  letI : ∀ i, LocallyPathConnectedSpace ↥(C i) := hl
  let f : (Σ i, ↥(C i)) → ↥(⋃ i, C i) :=
    fun z => ⟨z.2.val, mem_iUnion.mpr ⟨z.1, z.2.property⟩⟩
  have hv : Continuous (fun z : Σ i, ↥(C i) => z.2.val) :=
    continuous_sigma fun _ => continuous_subtype_val
  have hf : Continuous f := hv.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact ⟨⟨i, ⟨x.val, hi⟩⟩, rfl⟩
  exact (Topology.IsQuotientMap.of_surjective_continuous hs hf).locallyPathConnectedSpace

private theorem image_locallyPathConnected
    (e : stablePlane ≃ₜ stablePlane) (S : Set stablePlane)
    (hS : LocallyPathConnectedSpace ↥S) :
    LocallyPathConnectedSpace ↥(e '' S) := by
  letI : LocallyPathConnectedSpace ↥S := hS
  exact (e.image S).isQuotientMap.locallyPathConnectedSpace

private def planeSetHomeomorph (S : Set R4) (hS : S ⊆ stablePlane) :
    ↥S ≃ₜ ↥(Subtype.val ⁻¹' S : Set stablePlane) where
  toFun x := ⟨⟨x.val, hS x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem planePair_compact (i : Coloured.Colour) (c : Fin 37)
    (j : Coloured.Colour) : IsCompact (planePair i c j) := by
  let S := Coloured.pairSet (Coloured.Kernel.state (i, c, j))
  letI : CompactSpace ↥S :=
    isCompact_iff_compactSpace.mp (Coloured.pairSet_compact _)
  exact isCompact_iff_compactSpace.mpr
    (planeSetHomeomorph S (Coloured.pairSet_plane _)).compactSpace

private theorem planeParent_locallyPathConnected
    (p : Coloured.Common.OccurrenceData.ParentId) :
    LocallyPathConnectedSpace ↥(planeParent p) := by
  letI : LocallyPathConnectedSpace ↥(Coloured.Common.Parents.K p) :=
    Coloured.Common.Parents.original_parents_locallyPathConnected p
  exact (planeSetHomeomorph (Coloured.Common.Parents.K p)
    (Coloured.Common.Parents.K_plane p)).isQuotientMap.locallyPathConnectedSpace

/-! The first 54 Common.config entries are genuine two-colour whole
contacts. Their topology is obtained internally from parentId or finiteIds. -/
private def catalogueId (r : Fin 54) : Coloured.Common.Data.StateId :=
  ⟨r.val, by omega⟩

private def planeCatalogue (r : Fin 54) : Set stablePlane :=
  Subtype.val ⁻¹' Coloured.Common.contact (catalogueId r)

private theorem catalogue_parent_or_finite (r : Fin 54) :
    (∃ p : Coloured.Common.OccurrenceData.ParentId,
      Coloured.Common.OccurrenceData.parentId p = catalogueId r) ∨
      catalogueId r ∈ Coloured.Common.FiniteData.finiteIds := by
  fin_cases r <;> decide +kernel

private theorem planeCatalogue_locallyPathConnected (r : Fin 54) :
    LocallyPathConnectedSpace ↥(planeCatalogue r) := by
  rcases catalogue_parent_or_finite r with ⟨p, hp⟩ | hf
  · change LocallyPathConnectedSpace
      ↥(Subtype.val ⁻¹' Coloured.Common.contact (catalogueId r) : Set stablePlane)
    rw [← hp]
    exact planeParent_locallyPathConnected p
  · have hfin : (planeCatalogue r).Finite := by
      unfold planeCatalogue
      exact (Coloured.Common.finite_contact hf).preimage
        (fun _ _ _ _ h => Subtype.ext h)
    letI : Finite ↥(planeCatalogue r) := hfin.to_subtype
    infer_instance

private def wholePair (i : Coloured.Colour) (q : Z4)
    (j : Coloured.Colour) : Set stablePlane :=
  {x | (x : R4) ∈ Coloured.tile i ∧ (x : R4) - proj q ∈ Coloured.tile j}

private theorem planeCatalogue_wholePair (r : Fin 54)
    (i : Coloured.Colour) (q : Z4) (j : Coloured.Colour)
    (hc : Coloured.Common.Data.config (catalogueId r) = [(i, 0), (j, q)]) :
    planeCatalogue r = wholePair i q j := by
  ext x
  change (x : R4) ∈ Coloured.Common.realize
    (Coloured.Common.Data.config (catalogueId r)) ↔
      ((x : R4) ∈ Coloured.tile i ∧ (x : R4) - proj q ∈ Coloured.tile j)
  rw [hc]
  constructor
  · intro hx
    refine ⟨?_, hx.2 (j, q) (by simp)⟩
    simpa only [proj_zero, sub_zero] using hx.2 (i, 0) (by simp)
  · intro hx
    refine ⟨x.property, ?_⟩
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simpa only [proj_zero, sub_zero] using hx.1
    · exact hx.2

private def shiftHomeomorph (q : Z4) : stablePlane ≃ₜ stablePlane :=
  planeVectorTranslation ⟨proj q, total_P _⟩

/-! Reversal is an exact translation of the entire original pair carrier. -/
private theorem wholePair_reverse (i : Coloured.Colour) (q : Z4)
    (j : Coloured.Colour) :
    wholePair i q j = shiftHomeomorph q '' wholePair j (-q) i := by
  ext x
  constructor
  · intro hx
    let y : stablePlane :=
      ⟨(x : R4) - proj q, stable_difference x.property (total_P _)⟩
    refine ⟨y, ⟨hx.2, ?_⟩, ?_⟩
    · change ((x : R4) - proj q) - proj (-q) ∈ Coloured.tile i
      rw [proj_neg, sub_neg_eq_add, sub_add_cancel]
      exact hx.1
    · apply Subtype.ext
      change proj q + ((x : R4) - proj q) = (x : R4)
      abel
  · rintro ⟨y, hy, rfl⟩
    change proj q + (y : R4) ∈ Coloured.tile i ∧
      (proj q + (y : R4)) - proj q ∈ Coloured.tile j
    constructor
    · have he : proj q + (y : R4) = (y : R4) - proj (-q) := by
        rw [proj_neg]
        abel
      rw [he]
      exact hy.2
    · rw [add_sub_cancel_left]
      exact hy.1

/-! These are finite actual bindings, used only after the corresponding
native whole-set identities have been proved. No LPC is an input here. -/
private def KnownPair (i : Coloured.Colour) (c : Fin 37)
    (j : Coloured.Colour) : Prop :=
  0 < Coloured.Kernel.rank (i, c, j) ∨
    (∃ k : Fin 38, Coloured.Kernel.singletonId k = (i, c, j)) ∨
    (∃ r : Fin 54, Coloured.Common.Data.config (catalogueId r) =
      [(i, 0), (j, Coloured.Kernel.carryVector c)]) ∨
    (∃ r : Fin 54, Coloured.Common.Data.config (catalogueId r) =
      [(j, 0), (i, -Coloured.Kernel.carryVector c)])

private instance knownPairDecidable (i : Coloured.Colour) (c : Fin 37)
    (j : Coloured.Colour) : Decidable (KnownPair i c j) := by
  unfold KnownPair
  infer_instance

private theorem knownPair_locallyPathConnected (i : Coloured.Colour)
    (c : Fin 37) (j : Coloured.Colour) (hk : KnownPair i c j) :
    LocallyPathConnectedSpace ↥(planePair i c j) := by
  rcases hk with hr | ⟨k, hk⟩ | ⟨r, hc⟩ | ⟨r, hc⟩
  · rw [planePair_empty i c j hr]
    infer_instance
  · rw [planePair_singleton i c j k hk]
    infer_instance
  · have he : planeCatalogue r = planePair i c j :=
      planeCatalogue_wholePair r i (Coloured.Kernel.carryVector c) j hc
    rw [← he]
    exact planeCatalogue_locallyPathConnected r
  · have he : planeCatalogue r =
        wholePair j (-Coloured.Kernel.carryVector c) i :=
      planeCatalogue_wholePair r j (-Coloured.Kernel.carryVector c) i hc
    change LocallyPathConnectedSpace
      ↥(wholePair i (Coloured.Kernel.carryVector c) j)
    rw [wholePair_reverse i (Coloured.Kernel.carryVector c) j, ← he]
    exact image_locallyPathConnected _ _ (planeCatalogue_locallyPathConnected r)

private def equalCarry : Fin 19 → Fin 37 :=
  ![2, 4, 6, 8, 9, 11, 13, 14, 16, 18, 20, 22, 23, 25, 27, 28, 30, 32, 34]

private def mixedCarry : Fin 28 → Fin 37 :=
  ![14, 19, 21, 24, 26, 20, 23, 25, 29, 31, 33, 28, 30, 32, 34, 36,
    9, 19, 21, 24, 20, 23, 25, 33, 14, 19, 20, 25]

private def mixedColour : Fin 28 → Coloured.Colour :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]

private theorem equal_carry_binding (k : Fin 19) :
    Coloured.Kernel.carryVector (equalCarry k) =
      R148CarryCoordinates.toNative (equalArchiveCarry k) := by
  fin_cases k <;> decide +kernel

private theorem mixed_frame_binding (k : Fin 28) :
    mixedGap k = (word [mixedColour k]).length ∧
      archivePhysicalOffset (mixedPhysicalShift k) =
        Coloured.Kernel.carryVector (mixedCarry k) +
          wordShift (word [mixedColour k]) := by
  fin_cases k <;> decide +kernel

private theorem equal_nonzero_known (k : Fin 19) (hk : k ≠ 9)
    (i j : Coloured.Colour) : KnownPair i (equalCarry k) j := by
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals first | exact (hk rfl).elim | decide +kernel

private theorem mixed_known (k : Fin 28) (i : Coloured.Colour) :
    KnownPair i (mixedCarry k) (mixedColour k) := by
  fin_cases k <;> fin_cases i <;> decide +kernel

private theorem normalForm_zero_image (q : Z4) :
    normalFormHomeomorph 0 q '' planeTranslate 0 =
      {x : stablePlane | (x : R4) - proj q ∈ originalTile} := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have hv : proj q + (y : R4) = (x : R4) := by
      have hv := congrArg Subtype.val he
      rw [normalFormHomeomorph_val] at hv
      exact hv
    change (x : R4) - proj q ∈ originalTile
    rw [← hv, add_sub_cancel_left]
    simpa only [planeTranslate, translatedTile_zero, Set.mem_ofPred_eq] using hy
  · intro hx
    let y : stablePlane :=
      ⟨(x : R4) - proj q, stable_difference x.property (total_P _)⟩
    refine ⟨y, ?_, ?_⟩
    · change ((x : R4) - proj q) ∈ translatedTile 0
      rw [translatedTile_zero]
      exact hx
    · apply Subtype.ext
      rw [normalFormHomeomorph_val]
      change proj q + ((x : R4) - proj q) = (x : R4)
      abel

private theorem equal_model_whole_colours (k : Fin 19) :
    modelCarrier (.inl k) =
      ⋃ i : Coloured.Colour, ⋃ j : Coloured.Colour, planePair i (equalCarry k) j := by
  change planeTranslate 0 ∩
    normalFormHomeomorph 0 (R148CarryCoordinates.toNative (equalArchiveCarry k)) ''
      planeTranslate 0 = _
  rw [← equal_carry_binding k, normalForm_zero_image]
  ext x
  constructor
  · intro hx
    have hleft : (x : R4) ∈ originalTile := by
      simpa only [planeTranslate, translatedTile_zero, Set.mem_ofPred_eq] using hx.1
    have hright : (x : R4) - proj (Coloured.Kernel.carryVector (equalCarry k)) ∈
        originalTile := hx.2
    rw [← Coloured.tiles_cover] at hleft hright
    obtain ⟨i, hi⟩ := mem_iUnion.mp hleft
    obtain ⟨j, hj⟩ := mem_iUnion.mp hright
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hi, hj⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    refine ⟨?_, Coloured.tile_subset j hj.2⟩
    change (x : R4) ∈ translatedTile 0
    rw [translatedTile_zero]
    exact Coloured.tile_subset i hj.1

private theorem mixed_model_whole_colours (k : Fin 28) :
    modelCarrier (.inr k) = returnOverlap (mixedCarry k) (mixedColour k) := by
  obtain ⟨hlen, hoff⟩ := mixed_frame_binding k
  have he (z : stablePlane) :
      normalFormHomeomorph (mixedGap k) (archivePhysicalOffset (mixedPhysicalShift k)) z =
        returnFrame (Coloured.Kernel.carryVector (mixedCarry k)) (mixedColour k) z := by
    apply Subtype.ext
    rw [normalFormHomeomorph_val, returnFrame_val, hlen, hoff, proj_add]
  have himg :
      normalFormHomeomorph (mixedGap k) (archivePhysicalOffset (mixedPhysicalShift k)) ''
          planeTranslate 0 =
        returnFrame (Coloured.Kernel.carryVector (mixedCarry k)) (mixedColour k) ''
          planeTranslate 0 := image_congr (fun z _ => he z)
  change planeTranslate 0 ∩
    normalFormHomeomorph (mixedGap k) (archivePhysicalOffset (mixedPhysicalShift k)) ''
      planeTranslate 0 = _
  rw [himg, returnFrame_tile]
  ext x
  change ((x : R4) ∈ translatedTile 0 ∧ _) ↔ _
  rw [translatedTile_zero]
  rfl

private theorem equal_zero_model : modelCarrier (.inl 9) = planeTranslate 0 := by
  change planeTranslate 0 ∩
    normalFormHomeomorph 0 (R148CarryCoordinates.toNative (equalArchiveCarry 9)) ''
      planeTranslate 0 = planeTranslate 0
  have hoff : R148CarryCoordinates.toNative (equalArchiveCarry 9) = 0 := by decide
  rw [hoff, normalForm_zero_image]
  ext x
  change ((x : R4) ∈ translatedTile 0 ∧ (x : R4) - proj 0 ∈ originalTile) ↔
    (x : R4) ∈ translatedTile 0
  simp only [translatedTile_zero, proj_zero, sub_zero, and_self]

/-! The complete original tile is LPC from actual closed shrinking
cylinders, not from connectedness of an adjacency graph. -/
private theorem tile_small_path_neighborhoods :
    ∀ x : originalTile, ∀ U ∈ 𝓝 x,
      ∃ V ∈ 𝓝 x, IsPathConnected V ∧ V ⊆ U := by
  apply small_path_neighborhoods_of_finite_covers
    (fun n => Fin (16 * n) → Bool) tileRelativePiece
  · intro n d
    exact (tileDepthPiece_compact _ _).isClosed.preimage continuous_subtype_val
  · intro n d
    have h := affineWord_pathConnected (doubleWord d)
    change IsPathConnected (tileDepthPiece (16 * n) d) at h
    rw [← tileRelativePiece_image] at h
    exact (Topology.IsEmbedding.subtypeVal.isPathConnected_iff).mpr h
  · intro n x
    exact tileDepthPiece_cover (16 * n) x.property
  · intro ε hε
    have hp : Tendsto (fun n : ℕ => (1 / 9 : ℝ)^n * 18) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        (by norm_num : |(1 / 9 : ℝ)| < 1)
      simpa using h.mul_const 18
    obtain ⟨n, hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
    exact ⟨n, fun d x hx y hy =>
      lt_of_le_of_lt (tileDepthPiece_diameter n d hx hy) hn⟩

private theorem originalTile_locallyPathConnected : LocallyPathConnectedSpace originalTile := by
  refine ⟨fun x => ⟨fun U => ?_⟩⟩
  constructor
  · intro hU
    obtain ⟨V, hV, hpath, hsub⟩ := tile_small_path_neighborhoods x U hU
    exact ⟨V, ⟨hV, hpath⟩, hsub⟩
  · rintro ⟨V, ⟨hV, _⟩, hsub⟩
    exact Filter.mem_of_superset hV hsub

private theorem planeTile_eq :
    planeTranslate 0 = (Subtype.val ⁻¹' originalTile : Set stablePlane) := by
  ext x
  change (x : R4) ∈ translatedTile 0 ↔ (x : R4) ∈ originalTile
  rw [translatedTile_zero]

private theorem planeTile_compact : IsCompact (planeTranslate 0) := by
  rw [planeTile_eq]
  letI : CompactSpace originalTile := isCompact_iff_compactSpace.mp originalTile_isCompact
  exact isCompact_iff_compactSpace.mpr
    (planeSetHomeomorph originalTile originalTile_subset_plane).compactSpace

private theorem planeTile_locallyPathConnected :
    LocallyPathConnectedSpace ↥(planeTranslate 0) := by
  rw [planeTile_eq]
  letI : LocallyPathConnectedSpace originalTile := originalTile_locallyPathConnected
  exact (planeSetHomeomorph originalTile
    originalTile_subset_plane).isQuotientMap.locallyPathConnectedSpace

private theorem model_compact (m : ModelId) : IsCompact (modelCarrier m) := by
  unfold modelCarrier
  exact planeTile_compact.inter_right
    (planeTile_compact.image (normalFormHomeomorph (modelGap m) (modelOffset m)).continuous).isClosed

/-- Every literal FQ stopping-pair model is a compact locally path
connected WHOLE original carrier. No topology premise is supplied. -/
theorem all_stopping_pair_models_compact_locallyPathConnected (m : ModelId) :
    IsCompact (modelCarrier m) ∧ LocallyPathConnectedSpace ↥(modelCarrier m) := by
  refine ⟨model_compact m, ?_⟩
  rcases m with k | k
  · by_cases hk : k = 9
    · subst k
      rw [equal_zero_model]
      exact planeTile_locallyPathConnected
    · rw [equal_model_whole_colours]
      apply finite_compact_union_locallyPathConnected
      · intro i
        exact isCompact_iUnion (fun j => planePair_compact i (equalCarry k) j)
      · intro i
        apply finite_compact_union_locallyPathConnected
        · intro j
          exact planePair_compact i (equalCarry k) j
        · intro j
          exact knownPair_locallyPathConnected i (equalCarry k) j
            (equal_nonzero_known k hk i j)
  · rw [mixed_model_whole_colours, returnOverlap_whole_colours]
    apply finite_compact_union_locallyPathConnected
    · intro i
      exact planePair_compact i (mixedCarry k) (mixedColour k)
    · intro i
      exact knownPair_locallyPathConnected i (mixedCarry k) (mixedColour k) (mixed_known k i)

/-! This is the original-object exit. The model, ordering, and all-tail
whole equality are derived by FQ from the original StopsAt hypotheses. -/
/-- Every pair of complete original cells at the same stopping threshold
is compact and LPC, including the genuine empty-word case at threshold zero. -/
theorem actual_stopping_pair_compact_locallyPathConnected
    (q : ℕ) (b c : Blocks) (hb : StopsAt q b) (hc : StopsAt q c) :
    IsCompact (planeCell b ∩ planeCell c) ∧
      LocallyPathConnectedSpace ↥(planeCell b ∩ planeCell c) := by
  rcases all_threshold_stopping_pair_whole_classified q b c hb hc with
    hempty | ⟨short, long, m, _, _, _, _, hwhole⟩
  · rw [hempty]
    exact ⟨isCompact_empty, inferInstance⟩
  · rw [hwhole]
    obtain ⟨hcompact, hlpc⟩ := all_stopping_pair_models_compact_locallyPathConnected m
    exact ⟨hcompact.image (wordHomeomorph (word short)).continuous,
      image_locallyPathConnected _ _ hlpc⟩

/-! Internal finite-predicate consumption route. All geometry comes from
the actual StopsAt fields; the old predicate selects entire original cells.
Finiteness is derived from stoppingWords_finite, not supplied by the caller. -/
private theorem stopping_predicate_attachment_compact_locallyPathConnected
    (q : ℕ) (P : Blocks → Prop) (newCell : Blocks) (hn : StopsAt q newCell) :
    IsCompact ((⋃ b : {b : Blocks // StopsAt q b ∧ P b}, planeCell b.val) ∩
      planeCell newCell) ∧
    LocallyPathConnectedSpace
      ↥((⋃ b : {b : Blocks // StopsAt q b ∧ P b}, planeCell b.val) ∩
        planeCell newCell) := by
  classical
  have hfinite : {b : Blocks | StopsAt q b ∧ P b}.Finite :=
    (stoppingWords_finite q).subset (fun _ hb => hb.1)
  letI : Finite {b : Blocks // StopsAt q b ∧ P b} := hfinite.to_subtype
  let C : {b : Blocks // StopsAt q b ∧ P b} → Set stablePlane :=
    fun b => planeCell b.val ∩ planeCell newCell
  have he :
      (⋃ b : {b : Blocks // StopsAt q b ∧ P b}, planeCell b.val) ∩ planeCell newCell =
        ⋃ b : {b : Blocks // StopsAt q b ∧ P b}, C b := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨b, hb, hn⟩
    · intro hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨b, hb.1⟩, hb.2⟩
  have hgeometry (b : {b : Blocks // StopsAt q b ∧ P b}) :
      IsCompact (C b) ∧ LocallyPathConnectedSpace ↥(C b) :=
    actual_stopping_pair_compact_locallyPathConnected q b.val newCell b.property.1 hn
  rw [he]
  exact ⟨isCompact_iUnion (fun b => (hgeometry b).1),
    finite_compact_union_locallyPathConnected C (fun b => (hgeometry b).1)
      (fun b => (hgeometry b).2)⟩

end RauzyN4.R148AllStoppingPairModelsLPC
