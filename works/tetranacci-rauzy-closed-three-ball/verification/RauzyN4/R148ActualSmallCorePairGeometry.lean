import RauzyN4.R148ActualGoodProfilePortGeometryData
import RauzyN4.R148ActualGoodProfileTreeWitness
import RauzyN4.R148SecondReturnCarrierModels
import RauzyN4.RootLocalPaths
import RauzyN4.R148AffineRootMemberBoundary
import RauzyN4.CommonPointFiniteSets
import Mathlib.Tactic

/-!
UNCOMPILED workspace candidate, 2026-10-22. No Lean/lake/native/audit/lease
was run. This copies the accepted whole-carrier mixed-model proof from GP
into a fresh namespace, expands the root table to ALL twelve actual roots,
and adds the reversed equal singleton 2 to the genuine singleton table.
It never cites a `_private` name and does not alter frozen GP.

The public result is genuine path connectedness of the actual normalized
whole model, including every infinite suffix. Pair-component counts in the
frozen JSON are not premises. No pi1 zero result is claimed here.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualSmallCorePairGeometry
open OriginalStopping AffineCylinderInteriors Coloured.Common
open R148ActualMacroPredecessorNormalization
open R148ActualStoppingPairAdmissionBridge
open R148ActualRecursivePortRootIdentifications
open R148ActualRecursivePortDecomposition
open R148FullReturnContactNormalization R148MacroReturnContactModels
open R148SecondReturnCarrierModels
open R148ActualGoodProfileTreeWitnessData R148ActualGoodProfileTreeWitness
open R148ActualGoodProfilePortGeometryData

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 64000000
set_option maxRecDepth 100000

/-! Finite records below were rechecked by readback_model_geometry.py.
They select actual imported parent/singleton/bank definitions; the proofs
consume true whole carrier identities and true coding memberships. -/

private def mixedCarry : Fin 28 → Fin 37 :=
  ![14, 19, 21, 24, 26, 20, 23, 25, 29, 31, 33, 28, 30, 32, 34, 36, 9, 19, 21, 24, 20, 23, 25, 33, 14, 19, 20, 25]

private def mixedColour : Fin 28 → Coloured.Colour :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]

private def mixedActiveColour : Fin 28 → Fin 3 → Coloured.Colour :=
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 1, 1], ![1, 1, 1], ![1, 2, 2], ![1, 1, 1], ![1, 1, 1], ![1, 2, 3], ![1, 2, 3], ![2, 2, 2], ![0, 0, 0], ![0, 1, 2], ![0, 1, 1], ![0, 2, 2], ![0, 1, 1], ![0, 2, 2], ![0, 2, 3], ![1, 1, 1], ![1, 1, 1], ![0, 1, 2], ![0, 1, 3], ![0, 0, 0]]

private def mixedPieceSingleton : Fin 28 → Fin 3 → Bool :=
  ![![true, true, true], ![false, false, false], ![false, false, false], ![true, true, true], ![false, false, false], ![false, false, false], ![false, false, false], ![false, false, false], ![false, false, false], ![false, false, false], ![false, false, false], ![false, false, false], ![true, true, true], ![false, false, true], ![false, false, false], ![true, true, true], ![true, true, true], ![false, false, true], ![false, false, false], ![false, true, true], ![true, false, false], ![false, false, false], ![false, false, false], ![true, true, true], ![true, true, true], ![false, true, false], ![false, false, false], ![true, true, true]]

private def mixedPieceIndex : Fin 28 → Fin 3 → Fin 38 :=
  ![![5, 5, 5], ![3, 3, 3], ![8, 8, 8], ![10, 10, 10], ![15, 15, 15], ![6, 6, 6], ![10, 10, 10], ![13, 13, 13], ![23, 23, 23], ![24, 24, 24], ![26, 33, 33], ![22, 22, 22], ![21, 21, 21], ![25, 32, 36], ![27, 34, 37], ![31, 31, 31], ![3, 3, 3], ![4, 18, 26], ![9, 21, 21], ![12, 28, 28], ![8, 19, 19], ![11, 30, 30], ![14, 31, 36], ![22, 22, 22], ![14, 14, 14], ![5, 17, 29], ![7, 20, 35], ![11, 11, 11]]

private def mixedHubBank : Fin 28 → Coloured.Kernel.WitnessId :=
  ![23, 33, 40, 47, 52, 37, 45, 49, 93, 95, 56, 92, 94, 157, 133, 137, 18, 122, 90, 127, 38, 46, 50, 98, 70, 83, 39, 51]

private def mixedLeftBank : Fin 28 → Fin 3 → Coloured.Kernel.WitnessId :=
  ![![0, 0, 0], ![5, 5, 5], ![9, 9, 9], ![15, 15, 15], ![14, 14, 14], ![9, 9, 9], ![14, 14, 14], ![14, 14, 14], ![64, 64, 64], ![66, 66, 66], ![73, 108, 108], ![61, 61, 61], ![67, 67, 67], ![77, 116, 144], ![77, 116, 144], ![125, 125, 125], ![18, 18, 18], ![26, 73, 108], ![90, 90, 90], ![27, 127, 127], ![21, 59, 59], ![46, 105, 105], ![50, 106, 139], ![91, 91, 91], ![70, 70, 70], ![26, 73, 108], ![39, 87, 153], ![44, 44, 44]]

private def equalCarry : Fin 19 → Fin 37 :=
  ![2, 4, 6, 8, 9, 11, 13, 14, 16, 18, 20, 22, 23, 25, 27, 28, 30, 32, 34]

private def equalPointModel : Fin 4 → Fin 19 :=
  ![2, 4, 14, 16]

private def equalPointSingleton : Fin 4 → Fin 2 → Fin 38 :=
  ![![2, 2], ![3, 3], ![20, 20], ![21, 21]]

private def equalPointBank : Fin 4 → Fin 2 → Coloured.Kernel.WitnessId :=
  ![![15, 15], ![18, 18], ![91, 91], ![94, 94]]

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

private def mixedPiece (k : Fin 28) (t : Fin 3) : Set stablePlane :=
  planePair (mixedActiveColour k t) (mixedCarry k) (mixedColour k)

private def MixedPieceCertificate (k : Fin 28) (t : Fin 3) : Prop :=
  if mixedPieceSingleton k t then
    Coloured.Kernel.singletonId (mixedPieceIndex k t) =
      (mixedActiveColour k t, mixedCarry k, mixedColour k)
  else
    Data.config (OccurrenceData.parentId (mixedPieceIndex k t)) =
      [(mixedActiveColour k t, 0),
        (mixedColour k, Coloured.Kernel.carryVector (mixedCarry k))]

private instance (k : Fin 28) (t : Fin 3) : Decidable (MixedPieceCertificate k t) := by
  unfold MixedPieceCertificate
  infer_instance

private theorem mixed_piece_certificate (k : Fin 28) (t : Fin 3) :
    MixedPieceCertificate k t := by
  fin_cases k <;> fin_cases t <;> decide +kernel

private theorem mixed_piece_isPathConnected (k : Fin 28) (t : Fin 3) :
    IsPathConnected (mixedPiece k t) := by
  have h := mixed_piece_certificate k t
  unfold MixedPieceCertificate at h
  unfold mixedPiece
  split_ifs at h with hs
  · rw [planePair_singleton _ _ _ (mixedPieceIndex k t) h]
    exact isPathConnected_singleton _
  · rw [← planeParent_pair (mixedPieceIndex k t) _ _ _ h]
    exact planeParent_isPathConnected _

private theorem mixed_active_covers (k : Fin 28) (hk5 : k ≠ 5) (hk10 : k ≠ 10)
    (i : Coloured.Colour) :
    0 < Coloured.Kernel.rank (i, mixedCarry k, mixedColour k) ∨
      ∃ t : Fin 3, mixedActiveColour k t = i := by
  fin_cases k <;> fin_cases i
  all_goals first | exact (hk5 rfl).elim | exact (hk10 rfl).elim | decide +kernel

private def MixedHubCertificate (k : Fin 28) : Prop :=
  (Coloured.Kernel.witnessState (mixedHubBank k)).2.1 = mixedCarry k ∧
    (Coloured.Kernel.witnessState (mixedHubBank k)).2.2 = mixedColour k ∧
    ∀ t : Fin 3,
      Coloured.Kernel.witnessNum (mixedLeftBank k t) =
          Coloured.Kernel.witnessNum (mixedHubBank k) ∧
        (Coloured.Kernel.witnessState (mixedLeftBank k t)).1 = mixedActiveColour k t

private instance (k : Fin 28) : Decidable (MixedHubCertificate k) := by
  unfold MixedHubCertificate
  infer_instance

private theorem mixed_hub_certificate (k : Fin 28) (hk : k ≠ 18) :
    MixedHubCertificate k := by
  fin_cases k
  all_goals first | exact (hk rfl).elim | decide +kernel

private theorem bank_alias (a b : Coloured.Kernel.WitnessId)
    (h : Coloured.Kernel.witnessNum a = Coloured.Kernel.witnessNum b) :
    kernelPoint a = kernelPoint b := by
  apply Subtype.ext
  exact congrArg Coloured.Kernel.rationalPoint h

private theorem bank_in_pair (w l r : Coloured.Kernel.WitnessId)
    (i : Coloured.Colour) (c : Fin 37) (j : Coloured.Colour)
    (hlq : Coloured.Kernel.witnessNum l = Coloured.Kernel.witnessNum w)
    (hli : (Coloured.Kernel.witnessState l).1 = i)
    (hrq : Coloured.Kernel.witnessNum r = Coloured.Kernel.witnessNum w)
    (hrc : (Coloured.Kernel.witnessState r).2.1 = c)
    (hrj : (Coloured.Kernel.witnessState r).2.2 = j) :
    kernelPoint w ∈ planePair i c j := by
  have hl := Coloured.Kernel.witnessPoint_left l
  have hr := Coloured.Kernel.witnessPoint_right r
  change (kernelPoint l : R4) ∈ Coloured.tile (Coloured.Kernel.witnessState l).1 at hl
  change (kernelPoint r : R4) -
      proj (Coloured.Kernel.carryVector (Coloured.Kernel.witnessState r).2.1) ∈
      Coloured.tile (Coloured.Kernel.witnessState r).2.2 at hr
  rw [bank_alias l w hlq, hli] at hl
  rw [bank_alias r w hrq, hrc, hrj] at hr
  exact ⟨hl, hr⟩

private theorem mixed_hub_in_piece (k : Fin 28) (hk : k ≠ 18) (t : Fin 3) :
    kernelPoint (mixedHubBank k) ∈ mixedPiece k t := by
  obtain ⟨hc, hj, hleft⟩ := mixed_hub_certificate k hk
  obtain ⟨hq, hi⟩ := hleft t
  exact bank_in_pair (mixedHubBank k) (mixedLeftBank k t) (mixedHubBank k)
    _ _ _ hq hi rfl hc hj

private theorem rationalPoint_sub_proj (q r : Z4) :
    Coloured.Kernel.rationalPoint q - proj r =
      Coloured.Kernel.rationalPoint (q - (3 : ℤ) • r) := by
  unfold Coloured.Kernel.rationalPoint
  rw [proj_sub, Coloured.Kernel.proj_zsmul, smul_sub, smul_smul]
  norm_num [Coloured.Kernel.witnessDenominator]

/-! The coloured double carrier is NOT declared path connected. Both
actual points are absorbed by genuine whole parent memberships. -/
private theorem mixed10_double_pair :
    planePair 0 33 0 = {kernelPoint 56, kernelPoint 27} := by
  have hcfg : Data.config (FiniteData.doubleId 0) =
      [(0, 0), (0, Coloured.Kernel.carryVector 33)] := by decide +kernel
  have he : planePair 0 33 0 =
      (Subtype.val ⁻¹' contact (FiniteData.doubleId 0) : Set stablePlane) := by
    ext x
    change ((x : R4) ∈ Coloured.tile 0 ∧
      (x : R4) - proj (Coloured.Kernel.carryVector 33) ∈ Coloured.tile 0) ↔
        (x : R4) ∈ realize (Data.config (FiniteData.doubleId 0))
    rw [hcfg]
    constructor
    · intro hx
      refine ⟨x.property, ?_⟩
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · simpa only [proj_zero, sub_zero] using hx.1
      · exact hx.2
    · intro hx
      refine ⟨?_, hx.2 (0, Coloured.Kernel.carryVector 33) (by simp)⟩
      simpa only [proj_zero, sub_zero] using hx.2 (0, 0) (by simp)
  rw [he, contact_double]
  have ha : (kernelPoint 56 : R4) = doublePointA :=
    congrArg Coloured.Kernel.rationalPoint (by decide +kernel)
  have hb : (kernelPoint 27 : R4) = doublePointB :=
    congrArg Coloured.Kernel.rationalPoint (by decide +kernel)
  ext x
  change ((x : R4) = doublePointA ∨ (x : R4) = doublePointB) ↔
    (x = kernelPoint 56 ∨ x = kernelPoint 27)
  constructor
  · rintro (hx | hx)
    · exact Or.inl (Subtype.ext (hx.trans ha.symm))
    · exact Or.inr (Subtype.ext (hx.trans hb.symm))
  · rintro (rfl | rfl)
    · exact Or.inl ha
    · exact Or.inr hb

private theorem bank27_in_pair_two33zero : kernelPoint 27 ∈ planePair 2 33 0 := by
  constructor
  · have h := Coloured.Kernel.witnessPoint_left 127
    change (kernelPoint 127 : R4) ∈ Coloured.tile 2 at h
    rw [bank_alias 127 27 (by decide +kernel)] at h
    exact h
  · change Coloured.Kernel.witnessPoint 27 -
      proj (Coloured.Kernel.carryVector 33) ∈ Coloured.tile 0
    unfold Coloured.Kernel.witnessPoint
    rw [rationalPoint_sub_proj]
    have hq : Coloured.Kernel.witnessNum 27 -
        (3 : ℤ) • Coloured.Kernel.carryVector 33 = Coloured.Kernel.witnessNum 18 :=
      by decide +kernel
    rw [hq]
    exact Coloured.Kernel.witnessPoint_left 18

private theorem mixed10_double_absorbed :
    planePair 0 33 0 ⊆ planePair 1 33 0 ∪ planePair 2 33 0 := by
  rw [mixed10_double_pair]
  rintro x (hx | hx)
  · have he : x = kernelPoint 56 := hx
    subst x
    exact Or.inl (bank_in_pair 56 73 56 1 33 0
      (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel))
  · have he : x = kernelPoint 27 := hx
    subst x
    exact Or.inr bank27_in_pair_two33zero

private theorem fin3_iUnion {X : Type*} (S : Fin 3 → Set X) :
    (⋃ t : Fin 3, S t) = (S 0 ∪ S 1) ∪ S 2 := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx
    fin_cases t
    · exact Or.inl (Or.inl ht)
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht
  · rintro ((hx | hx) | hx)
    · exact mem_iUnion.mpr ⟨0, hx⟩
    · exact mem_iUnion.mpr ⟨1, hx⟩
    · exact mem_iUnion.mpr ⟨2, hx⟩

private theorem mixed_whole_piece_cover (k : Fin 28) :
    returnOverlap (mixedCarry k) (mixedColour k) = ⋃ t : Fin 3, mixedPiece k t := by
  by_cases hk5 : k = 5
  · subst k
    rw [fin3_iUnion]
    change returnOverlap 20 0 =
      (planePair 0 20 0 ∪ planePair 0 20 0) ∪ planePair 0 20 0
    rw [union_self, union_self, mixed20_whole_parent6]
    exact planeParent_pair 6 0 20 0 (by decide +kernel)
  by_cases hk10 : k = 10
  · subst k
    rw [fin3_iUnion]
    change returnOverlap 33 0 =
      (planePair 1 33 0 ∪ planePair 2 33 0) ∪ planePair 2 33 0
    rw [union_assoc, union_self, returnOverlap_four,
      planePair_empty 3 33 0 (by decide +kernel), union_empty,
      union_assoc, union_eq_right.mpr mixed10_double_absorbed]
  rw [returnOverlap_whole_colours]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases mixed_active_covers k hk5 hk10 i with hr | ⟨t, ht⟩
    · rw [planePair_empty i _ _ hr] at hi
      exact hi.elim
    · apply mem_iUnion.mpr
      refine ⟨t, ?_⟩
      change x ∈ planePair (mixedActiveColour k t) (mixedCarry k) (mixedColour k)
      rw [ht]
      exact hi
  · intro hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨mixedActiveColour k t, ht⟩

private theorem mixed_return_isPathConnected (k : Fin 28) :
    IsPathConnected (returnOverlap (mixedCarry k) (mixedColour k)) := by
  by_cases hk : k = 18
  · subst k
    exact return21_one_isPathConnected
  rw [mixed_whole_piece_cover]
  refine ⟨kernelPoint (mixedHubBank k),
    mem_iUnion.mpr ⟨0, mixed_hub_in_piece k hk 0⟩, ?_⟩
  intro y hy
  obtain ⟨t, ht⟩ := mem_iUnion.mp hy
  exact ((mixed_piece_isPathConnected k t).joinedIn
    _ (mixed_hub_in_piece k hk t) _ ht).mono
      (fun z hz => mem_iUnion.mpr ⟨t, hz⟩)

private theorem mixed_model_isPathConnected (k : Fin 28) :
    IsPathConnected (modelCarrier (.inr k)) := by
  rw [mixed_model_whole_colours]
  exact mixed_return_isPathConnected k

private def goodRootEqual : Fin 12 → Fin 19 :=
  ![0,1,3,5,6,8,10,12,13,15,17,18]
private def goodRootId (k : Fin 12) : Fin 12 := k

private theorem good_root_frame (k : Fin 12) :
    modelOffset (.inl (goodRootEqual k)) = rootAt (goodRootId k) := by
  fin_cases k <;> decide +kernel

private theorem normalForm_root_carrier (r : Fin 12) :
    planeTranslate 0 ∩
      normalFormHomeomorph 0 (rootAt r) '' planeTranslate 0 = planeRoot r := by
  have hA : IsA3 (rootAt r) :=
    (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1
  have hp : proj (rootAt r) = latticeVec (rootAt r) :=
    P_eq_self (latticeVec_mem hA)
  rw [normalForm_zero_image]
  ext x
  change ((x : R4) ∈ translatedTile 0 ∧
    (x : R4) - proj (rootAt r) ∈ originalTile) ↔
      ((x : R4) ∈ originalTile ∧ (x : R4) - latticeVec (rootAt r) ∈ originalTile)
  rw [translatedTile_zero, hp]

private theorem planeRoot_isPathConnected (r : Fin 12) :
    IsPathConnected (planeRoot r) :=
  (rootContact_isPathConnected r).preimage_coe
    (R148AffineRootMemberBoundary.rootContact_subset_plane r)

private theorem good_root_equal_isPathConnected (k : Fin 12) :
    IsPathConnected (modelCarrier (.inl (goodRootEqual k))) := by
  change IsPathConnected (planeTranslate 0 ∩
    normalFormHomeomorph 0 (modelOffset (.inl (goodRootEqual k))) '' planeTranslate 0)
  rw [good_root_frame, normalForm_root_carrier]
  exact planeRoot_isPathConnected _

private def EqualPointPairCertificate (t : Fin 4)
    (i j : Coloured.Colour) : Prop :=
  0 < Coloured.Kernel.rank (i, equalCarry (equalPointModel t), j) ∨
    ∃ s : Fin 2, Coloured.Kernel.singletonId (equalPointSingleton t s) =
      (i, equalCarry (equalPointModel t), j)

private instance (t : Fin 4) (i j : Coloured.Colour) :
    Decidable (EqualPointPairCertificate t i j) := by
  unfold EqualPointPairCertificate
  infer_instance

private theorem equal_point_pair_certificate (t : Fin 4) (i j : Coloured.Colour) :
    EqualPointPairCertificate t i j := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem equal_point_bank_binding (t : Fin 4) (s : Fin 2) :
    Coloured.Kernel.singletonWitness (equalPointSingleton t s) = equalPointBank t s ∧
      (Coloured.Kernel.witnessState (equalPointBank t s)).2.1 =
        equalCarry (equalPointModel t) := by
  fin_cases t <;> fin_cases s <;> decide +kernel

private theorem equal_point_model_whole (t : Fin 4) :
    modelCarrier (.inl (equalPointModel t)) =
      ⋃ s : Fin 2, ({kernelPoint (equalPointBank t s)} : Set stablePlane) := by
  rw [equal_model_whole_colours]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    rcases equal_point_pair_certificate t i j with hr | ⟨s, hs⟩
    · rw [planePair_empty _ _ _ hr] at hj
      exact hj.elim
    · rw [planePair_singleton _ _ _ (equalPointSingleton t s) hs,
        (equal_point_bank_binding t s).1] at hj
      exact mem_iUnion.mpr ⟨s, hj⟩
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    have he : x = kernelPoint (equalPointBank t s) := hs
    subst x
    have h := Coloured.Kernel.witnessPoint_mem (equalPointBank t s)
    change kernelPoint (equalPointBank t s) ∈
      planePair (Coloured.Kernel.witnessState (equalPointBank t s)).1
        (Coloured.Kernel.witnessState (equalPointBank t s)).2.1
        (Coloured.Kernel.witnessState (equalPointBank t s)).2.2 at h
    rw [(equal_point_bank_binding t s).2] at h
    exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, h⟩⟩

private theorem fin2_iUnion {X : Type*} (S : Fin 2 → Set X) :
    (⋃ s : Fin 2, S s) = S 0 ∪ S 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    fin_cases s
    · exact Or.inl hs
    · exact Or.inr hs
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨0, hx⟩
    · exact mem_iUnion.mpr ⟨1, hx⟩

private theorem equal_point_model_isPathConnected (t : Fin 4) :
    IsPathConnected (modelCarrier (.inl (equalPointModel t))) := by
  have hbank : equalPointBank t 1 = equalPointBank t 0 := by
    fin_cases t <;> decide +kernel
  rw [equal_point_model_whole, fin2_iUnion, hbank, union_self]
  exact isPathConnected_singleton _

/-- Exactly the two exceptional two-point models and the diagonal are
excluded. The diagonal is an entire tile and can be handled separately. -/
def NonexceptionalModel (m : ModelId) : Prop :=
  m ≠ .inl 7 ∧ m ≠ .inl 9 ∧ m ≠ .inl 11

/-- Genuine whole-carrier PC for every non-diagonal, non-two-point model.
The proof consumes original root geometry and original coding memberships,
not archive topology labels or a caller connectedness premise. -/
theorem nonexceptional_model_isPathConnected (m : ModelId)
    (hm : NonexceptionalModel m) : IsPathConnected (modelCarrier m) := by
  cases m with
  | inr k => exact mixed_model_isPathConnected k
  | inl k =>
    fin_cases k
    · exact good_root_equal_isPathConnected 0
    · exact good_root_equal_isPathConnected 1
    · exact equal_point_model_isPathConnected 0
    · exact good_root_equal_isPathConnected 2
    · exact equal_point_model_isPathConnected 1
    · exact good_root_equal_isPathConnected 3
    · exact good_root_equal_isPathConnected 4
    · exact (hm.1 rfl).elim
    · exact good_root_equal_isPathConnected 5
    · exact (hm.2.1 rfl).elim
    · exact good_root_equal_isPathConnected 6
    · exact (hm.2.2 rfl).elim
    · exact good_root_equal_isPathConnected 7
    · exact good_root_equal_isPathConnected 8
    · exact equal_point_model_isPathConnected 2
    · exact good_root_equal_isPathConnected 9
    · exact equal_point_model_isPathConnected 3
    · exact good_root_equal_isPathConnected 10
    · exact good_root_equal_isPathConnected 11

end RauzyN4.R148ActualSmallCorePairGeometry
