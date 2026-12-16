import RauzyN4.R148ActualStoppingPairAdmissionBridge
import RauzyN4.R148ActualSecondMacroMixedOpenCollapse

/-!
Four actual mixed stopping-pair classes have contractible open overlaps in
every ambient set containing both whole cells.  The exact classes are
mixed 2, 9, 18 and 19.  Their previously constructed one-disk or two-disk
contractions are transported by ONE ambient homeomorphism carrying BOTH
complete cells.  Matching words need not have any common prefix or belong
to either literal macro.  All infinite tails and multiple addresses remain.

The final theorem consumes the all-threshold whole-pair classifier.  No
caller-supplied retention, contraction, model classification, or finite
address sample is used.  The remaining mixed classes, full predecessor
inclusion pi1 surjectivity, and local open-side zero maps are not asserted.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualReturnDiskClassOpenPorts
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization
open R148ActualStoppingPairAdmissionBridge
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroReturnOpenPorts
open R148ActualSecondMacroMixedOpenCollapse

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Three whole single-disk types and the whole two-disk type. -/
def returnDiskModel : Fin 4 → Fin 28 := ![2, 9, 18, 19]

private def prototypeLong : Fin 4 → OriginalStopping.Blocks :=
  ![returnPortOld 0, returnPortOld 2, returnPortOld 4, returnPortOld 3]

private theorem prototype_frame_binding (i : Fin 4) :
    (word secondMacroNew0).length ≤ (word (prototypeLong i)).length ∧
    (word (prototypeLong i)).length - (word secondMacroNew0).length =
      modelGap (.inr (returnDiskModel i)) ∧
    normalizedOffset (word secondMacroNew0) (word (prototypeLong i)) =
      modelOffset (.inr (returnDiskModel i)) := by
  fin_cases i <;> decide +kernel

private theorem prototype_open_contractible (i : Fin 4) (P0 : Set stablePlane)
    (hP : planeCell secondMacroNew0 ∪ planeCell (prototypeLong i) ⊆ P0) :
    ContractibleSpace ↥((planeCell secondMacroNew0 ∩
      planeCell (prototypeLong i)) ∩ interior P0) := by
  fin_cases i
  · have hc := return_open_port_contractible 0 P0 hP
    rw [← first_four_return_open_ports_are_actual 0 (by decide) P0] at hc
    exact hc
  · have hc := return_open_port_contractible 2 P0 hP
    rw [← first_four_return_open_ports_are_actual 2 (by decide) P0] at hc
    exact hc
  · exact actual_mixed_open_contact_contractible P0 hP
  · have hc := return_open_port_contractible 3 P0 hP
    rw [← first_four_return_open_ports_are_actual 3 (by decide) P0] at hc
    exact hc

private def wholePairTransport
    (referenceShort short : OriginalStopping.Blocks) : stablePlane ≃ₜ stablePlane :=
  (wordHomeomorph (word referenceShort)).symm.trans (wordHomeomorph (word short))

private theorem wholePairTransport_cells
    (referenceShort referenceLong short long : OriginalStopping.Blocks)
    (hreference : (word referenceShort).length ≤ (word referenceLong).length)
    (htarget : (word short).length ≤ (word long).length)
    (hgap : (word referenceLong).length - (word referenceShort).length =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      normalizedOffset (word referenceShort) (word referenceLong)) :
    wholePairTransport referenceShort short '' planeCell referenceShort =
      planeCell short ∧
    wholePairTransport referenceShort short '' planeCell referenceLong =
      planeCell long := by
  have hn : normalizedCell short long = normalizedCell referenceShort referenceLong := by
    unfold normalizedCell
    rw [← hgap, hoff]
  constructor
  · rw [planeCell_eq_homeomorph_image referenceShort,
      planeCell_eq_homeomorph_image short, image_image]
    congr 1
    funext x
    simp [wholePairTransport]
  · rw [planeCell_eq_normalized_image referenceShort referenceLong hreference,
      planeCell_eq_normalized_image short long htarget, hn, image_image]
    congr 1
    funext x
    simp [wholePairTransport]

private theorem whole_pair_contractible_transport
    (referenceShort referenceLong short long : OriginalStopping.Blocks)
    (hreference : (word referenceShort).length ≤ (word referenceLong).length)
    (htarget : (word short).length ≤ (word long).length)
    (hgap : (word referenceLong).length - (word referenceShort).length =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      normalizedOffset (word referenceShort) (word referenceLong))
    (hprototype : ∀ (P : Set stablePlane),
      planeCell referenceShort ∪ planeCell referenceLong ⊆ P →
        ContractibleSpace ↥((planeCell referenceShort ∩ planeCell referenceLong) ∩ interior P))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    ContractibleSpace ↥((planeCell short ∩ planeCell long) ∩ interior P0) := by
  let e := wholePairTransport referenceShort short
  obtain ⟨hshort, hlong⟩ := wholePairTransport_cells
    referenceShort referenceLong short long hreference htarget hgap hoff
  change e '' planeCell referenceShort = planeCell short at hshort
  change e '' planeCell referenceLong = planeCell long at hlong
  have hpull : planeCell referenceShort ∪ planeCell referenceLong ⊆ e ⁻¹' P0 := by
    intro x hx
    rcases hx with hx | hx
    · apply hpair
      left
      rw [← hshort]
      exact mem_image_of_mem e hx
    · apply hpair
      right
      rw [← hlong]
      exact mem_image_of_mem e hx
  have himage : e '' ((planeCell referenceShort ∩ planeCell referenceLong) ∩
      interior (e ⁻¹' P0)) = (planeCell short ∩ planeCell long) ∩ interior P0 := by
    rw [← e.preimage_interior, image_inter e.injective,
      image_inter e.injective, hshort, hlong, image_preimage_eq _ e.surjective]
  letI : ContractibleSpace ↥((planeCell referenceShort ∩ planeCell referenceLong) ∩
      interior (e ⁻¹' P0)) := hprototype (e ⁻¹' P0) hpull
  rw [← himage]
  exact (e.image _).symm.contractibleSpace

/-- Every actual pair with one of the four literal mixed frames has a
contractible entire open overlap.  The two whole-cell inclusion is the only
ambient geometric premise.  In particular no macro membership is required. -/
theorem actual_return_disk_class_open_overlap_contractible
    (i : Fin 4) (short long : OriginalStopping.Blocks)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr (returnDiskModel i)) =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      modelOffset (.inr (returnDiskModel i)))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    ContractibleSpace ↥((planeCell short ∩ planeCell long) ∩ interior P0) := by
  obtain ⟨hr, hg, ho⟩ := prototype_frame_binding i
  exact whole_pair_contractible_transport secondMacroNew0 (prototypeLong i) short long
    hr hlen (hg.trans hgap) (hoff.trans ho.symm) (prototype_open_contractible i) P0 hpair

/-- Complete stopping-pair classification at every threshold, including
reverse orientation, together with the actual open contractions of all four
return-disk classes.  No assertion is made for unlisted mixed classes. -/
theorem all_threshold_whole_classification_with_return_disk_open_port
    (q : ℕ) (b c : OriginalStopping.Blocks) (hb : StopsAt q b) (hc : StopsAt q c) :
    planeCell b ∩ planeCell c = ∅ ∨
      ∃ (short long : OriginalStopping.Blocks) (m : ModelId),
        ((short = b ∧ long = c) ∨ (short = c ∧ long = b)) ∧
        (word short).length ≤ (word long).length ∧
        modelGap m = (word long).length - (word short).length ∧
        normalizedOffset (word short) (word long) = modelOffset m ∧
        planeCell b ∩ planeCell c = wordHomeomorph (word short) '' modelCarrier m ∧
        (∀ i : Fin 4, m = .inr (returnDiskModel i) →
          ∀ (P0 : Set stablePlane), planeCell b ∪ planeCell c ⊆ P0 →
            ContractibleSpace ↥((planeCell b ∩ planeCell c) ∩ interior P0)) := by
  rcases all_threshold_stopping_pair_whole_classified q b c hb hc with
    hempty | ⟨short, long, m, horient, hlen, hgap, hoff, hwhole⟩
  · exact Or.inl hempty
  · refine Or.inr ⟨short, long, m, horient, hlen, hgap, hoff, hwhole, ?_⟩
    intro i hm P0 hpair
    subst m
    rcases horient with ⟨hs, hl⟩ | ⟨hs, hl⟩
    · have hp : planeCell short ∪ planeCell long ⊆ P0 := by
        rw [hs, hl]
        exact hpair
      have hcontract := actual_return_disk_class_open_overlap_contractible
        i short long hlen hgap hoff P0 hp
      rw [hs, hl] at hcontract
      exact hcontract
    · have hp : planeCell short ∪ planeCell long ⊆ P0 := by
        rw [hs, hl, union_comm (planeCell c) (planeCell b)]
        exact hpair
      have hcontract := actual_return_disk_class_open_overlap_contractible
        i short long hlen hgap hoff P0 hp
      rw [hs, hl, inter_comm (planeCell c) (planeCell b)] at hcontract
      exact hcontract

end RauzyN4.R148ActualReturnDiskClassOpenPorts
