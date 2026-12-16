import RauzyN4.R148AllStoppingPairModelsLPC
import RauzyN4.R148ActualSecondMacroNew1OpenPortCover
import Mathlib.Topology.Connected.PathConnected

/-!
All nineteen equal-scale types in the COMPLETE stopping-pair classification.

The hypotheses concern actual whole stopping words and an ambient set
containing both complete cells.  No atlas model, path-component bound,
intrinsic-interior retention, or finite coloured query is a caller input.

The twelve disk types use the previously proved ambient root retention
theorem.  The six point types are finite WHOLE SETS by the original rank
and singleton kernel, with all sixteen colour pairs checked for each type.
The diagonal type uses the dense path-connected actual cell interior in
the locally path-connected whole cell.  Arbitrary open cuts of closed
finite-component spaces are never asserted to have finite components.

Mixed-scale types and local open-side pi1 vanishing are not asserted here.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualEqualScaleOpenComponents
open OriginalStopping AffineCylinderInteriors
open R148ActualStoppingPairAdmissionBridge
open R148ActualMacroPredecessorNormalization
open R148ActualRecursivePortRootIdentifications
open R148ActualFirstMacroFourContacts
open R148ActualSecondMacroNew1OpenPortCover
open R148MacroReturnContactModels

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private def equalCarry : Fin 19 → Fin 37 :=
  ![2, 4, 6, 8, 9, 11, 13, 14, 16, 18, 20, 22, 23, 25, 27, 28, 30, 32, 34]

private def pointModel : Fin 6 → Fin 19 := ![2, 4, 7, 11, 14, 16]

private theorem equal_carry_binding (k : Fin 19) :
    Coloured.Kernel.carryVector (equalCarry k) =
      R148CarryCoordinates.toNative (equalArchiveCarry k) := by
  fin_cases k <;> decide +kernel

private theorem equal_type_exhaustive (k : Fin 19) :
    k = 9 ∨ (∃ r : Fin 12, modelOffset (.inl k) = rootAt r) ∨
      ∃ t : Fin 6, pointModel t = k := by
  fin_cases k <;> decide +kernel

private theorem point_type_coloured_kernel (t : Fin 6)
    (i j : Coloured.Colour) :
    0 < Coloured.Kernel.rank (i, equalCarry (pointModel t), j) ∨
      ∃ s : Fin 38,
        Coloured.Kernel.singletonId s = (i, equalCarry (pointModel t), j) := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> decide +kernel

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

private theorem point_model_finite (t : Fin 6) :
    (modelCarrier (.inl (pointModel t))).Finite := by
  rw [equal_model_whole_colours]
  apply Set.finite_iUnion
  intro i
  apply Set.finite_iUnion
  intro j
  rcases point_type_coloured_kernel t i j with hr | ⟨s, hs⟩
  · rw [planePair_empty i (equalCarry (pointModel t)) j hr]
    exact Set.finite_empty
  · rw [planePair_singleton i (equalCarry (pointModel t)) j s hs]
    exact Set.finite_singleton _

private theorem diagonal_model : modelCarrier (.inl 9) = planeTranslate 0 := by
  change planeTranslate 0 ∩
    normalFormHomeomorph 0 (R148CarryCoordinates.toNative (equalArchiveCarry 9)) ''
      planeTranslate 0 = planeTranslate 0
  have hoff : R148CarryCoordinates.toNative (equalArchiveCarry 9) = 0 := by
    decide +kernel
  rw [hoff, normalForm_zero_image]
  ext x
  change ((x : R4) ∈ translatedTile 0 ∧ (x : R4) - proj 0 ∈ originalTile) ↔
    (x : R4) ∈ translatedTile 0
  simp only [translatedTile_zero, proj_zero, sub_zero, and_self]

private theorem whole_cell_locallyPathConnected (b : OriginalStopping.Blocks) :
    LocallyPathConnectedSpace ↥(planeCell b) := by
  have ht := (R148AllStoppingPairModelsLPC.all_stopping_pair_models_compact_locallyPathConnected
    (.inl (9 : Fin 19))).2
  rw [diagonal_model] at ht
  letI : LocallyPathConnectedSpace ↥(planeTranslate 0) := ht
  rw [planeCell_eq_homeomorph_image]
  exact ((wordHomeomorph (word b)).image (planeTranslate 0)).isQuotientMap.locallyPathConnectedSpace

private theorem whole_cell_open_cut_pathConnected (b : OriginalStopping.Blocks)
    (P0 : Set stablePlane) (hP : planeCell b ⊆ P0) :
    IsPathConnected (planeCell b ∩ interior P0) := by
  letI : LocallyPathConnectedSpace ↥(planeCell b) := whole_cell_locallyPathConnected b
  let H : Set ↥(planeCell b) := Subtype.val ⁻¹' interior (planeCell b)
  let U : Set ↥(planeCell b) := Subtype.val ⁻¹' interior P0
  have hUopen : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hHpath : IsPathConnected H :=
    (planeCell_interior_isPathConnected b).preimage_coe interior_subset
  have hHU : H ⊆ U := fun _ hx => interior_mono hP hx
  have hclosure (x : ↥(planeCell b)) : x ∈ closure H := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hx : x.val ∈ closure (interior (planeCell b)) := by
      rw [planeCell_regular_closed]
      exact x.property
    obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx ε hε
    refine ⟨⟨y, interior_subset hy⟩, hy, ?_⟩
    simpa only [Subtype.dist_eq] using hyx
  obtain ⟨a, ha⟩ := (planeCell_interior_isPathConnected b).nonempty
  let aC : ↥(planeCell b) := ⟨a, interior_subset ha⟩
  have haH : aC ∈ H := ha
  have haE : a ∈ planeCell b ∩ interior P0 :=
    ⟨interior_subset ha, interior_mono hP ha⟩
  have hj (x : stablePlane) (hx : x ∈ planeCell b ∩ interior P0) :
      JoinedIn (planeCell b ∩ interior P0) x a := by
    let xC : ↥(planeCell b) := ⟨x, hx.1⟩
    have hjoin : JoinedIn U xC aC :=
      join_from_closure_in_open hUopen hHpath hHU (hclosure xC) hx.2 haH
    have himage : (Subtype.val : ↥(planeCell b) → stablePlane) '' U ⊆
        planeCell b ∩ interior P0 := by
      rintro z ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    exact (hjoin.map continuous_subtype_val).mono himage
  rw [isPathConnected_iff]
  exact ⟨⟨a, haE⟩, fun x hx y hy => (hj x hx).trans (hj y hy).symm⟩

private theorem finite_components_of_pathConnected (S : Set stablePlane)
    (hS : IsPathConnected S) : Finite (ZerothHomotopy ↥S) := by
  letI : PathConnectedSpace ↥S := isPathConnected_iff_pathConnectedSpace.mp hS
  infer_instance

private theorem finite_components_of_finite (S : Set stablePlane)
    (hS : S.Finite) : Finite (ZerothHomotopy ↥S) := by
  letI : Finite ↥S := hS.to_subtype
  exact Finite.of_surjective ZerothHomotopy.mk ZerothHomotopy.mk_surjective

private theorem equal_frame_open_components_finite
    (k : Fin 19) (short long : OriginalStopping.Blocks)
    (hl : (word long).length = (word short).length)
    (hoff : normalizedOffset (word short) (word long) = modelOffset (.inl k))
    (P0 : Set stablePlane) (hP : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  have hwhole := whole_pair_eq_model_image short long (by omega) (.inl k)
    (by simp only [modelGap, hl, Nat.sub_self]) hoff
  rcases equal_type_exhaustive k with hk | ⟨r, hr⟩ | ⟨t, ht⟩
  · subst k
    rw [diagonal_model, ← planeCell_eq_homeomorph_image short] at hwhole
    rw [hwhole]
    exact finite_components_of_pathConnected _
      (whole_cell_open_cut_pathConnected short P0 (fun _ hx => hP (Or.inl hx)))
  · have hs : wordShift (word long) = wordShift (word short) +
        (integerM^[(word short).length]) (rootAt r) := by
      rw [normalizedOffset_spec (word short) (word long), hoff, hr]
    have hroot : planeCell short ∩ planeCell long = rootCarrier short r := by
      calc
        _ = planeCell long ∩ planeCell short := inter_comm _ _
        _ = _ := equal_scale_pair_root short long r hl hs
    rw [hroot]
    exact finite_components_of_pathConnected _
      (root_carrier_open_isPathConnected short long r hl hs P0 hP)
  · have hf : (planeCell short ∩ planeCell long).Finite := by
      rw [hwhole, ← ht]
      exact (point_model_finite t).image _
    exact finite_components_of_finite _ (hf.subset inter_subset_left)

private theorem mixed_gap_positive (k : Fin 28) : 0 < modelGap (.inr k) := by
  fin_cases k <;> decide +kernel

/-- Every same-threshold, same-scale pair of actual complete members has
finitely many ACTUAL path components after the open cut.  All nineteen
equal types, empty intersections, threshold zero and reverse ordering are
handled internally, without a caller classifier or geometry certificate. -/
theorem all_threshold_equal_scale_open_pair_path_components_finite
    (q : ℕ) (b c : OriginalStopping.Blocks) (hb : StopsAt q b) (hc : StopsAt q c)
    (heq : (word b).length = (word c).length)
    (P0 : Set stablePlane) (hP : planeCell b ∪ planeCell c ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell b ∩ planeCell c) ∩ interior P0)) := by
  rcases all_threshold_stopping_pair_whole_classified q b c hb hc with
    hempty | ⟨short, long, m, horient, _, hgap, hoff, _⟩
  · rw [hempty, empty_inter]
    exact finite_components_of_finite _ Set.finite_empty
  · have hl : (word long).length = (word short).length := by
      rcases horient with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht]
        exact heq.symm
      · rw [hs, ht]
        exact heq
    have hp : planeCell short ∪ planeCell long ⊆ P0 := by
      rcases horient with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht]
        exact hP
      · rw [hs, ht, union_comm]
        exact hP
    have hpair : planeCell b ∩ planeCell c = planeCell short ∩ planeCell long := by
      rcases horient with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [hs, ht]
      · rw [hs, ht]
        exact inter_comm _ _
    rcases m with k | k
    · rw [hpair]
      exact equal_frame_open_components_finite k short long hl hoff P0 hp
    · have hz : modelGap (.inr k) = 0 := by
        rw [hgap, hl, Nat.sub_self]
      have hpos := mixed_gap_positive k
      omega

/-- Both the genuine path-component quotient and the genuine connected-
component quotient of every actual equal-scale open pair are finite. -/
theorem all_threshold_equal_scale_open_pair_components_finite
    (q : ℕ) (b c : OriginalStopping.Blocks) (hb : StopsAt q b) (hc : StopsAt q c)
    (heq : (word b).length = (word c).length)
    (P0 : Set stablePlane) (hP : planeCell b ∪ planeCell c ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell b ∩ planeCell c) ∩ interior P0)) ∧
      Finite (ConnectedComponents ↥((planeCell b ∩ planeCell c) ∩ interior P0)) := by
  letI : Finite (ZerothHomotopy ↥((planeCell b ∩ planeCell c) ∩ interior P0)) :=
    all_threshold_equal_scale_open_pair_path_components_finite q b c hb hc heq P0 hP
  exact ⟨inferInstance, Finite.of_surjective
    (ZerothHomotopy.toConnectedComponents
      (X := ↥((planeCell b ∩ planeCell c) ∩ interior P0)))
    (ZerothHomotopy.toConnectedComponents_surjective
      (X := ↥((planeCell b ∩ planeCell c) ∩ interior P0)))⟩

end RauzyN4.R148ActualEqualScaleOpenComponents
