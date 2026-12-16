import RauzyN4.R148ActualFirstMacroFourContacts

/-! Whole-contact normalization with an ENTIRE retained return colour.
The gap may be one, two, three or four binary digits. No finite point query
or chosen address replaces the full cylinder on either side. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148FullReturnContactNormalization
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualRecursivePortDecomposition R148ActualMacroPredecessorNormalization
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

theorem return_cell_colour (j : Coloured.Colour) :
    planeCell [j] = (Subtype.val ⁻¹' Coloured.tile j : Set stablePlane) := by
  ext x
  constructor
  · rintro ⟨d,hd,hx⟩
    apply (Coloured.tile_codes j (x : R4)).mpr
    refine ⟨d,(word_admissible_iff [j] d).mp hd,?_⟩
    simpa only [word,List.append_nil,prefixRight_returnWord] using hx
  · intro hx
    obtain ⟨d,hd,he⟩ := (Coloured.tile_codes j (x : R4)).mp hx
    refine ⟨d,word_prefix_admissible [j] hd,?_⟩
    simpa only [word,List.append_nil,prefixRight_returnWord] using he

def returnFrame (q : Z4) (j : Coloured.Colour) : stablePlane ≃ₜ stablePlane :=
  (wordHomeomorph (word [j])).trans (planeVectorTranslation ⟨proj q,total_P _⟩)

theorem returnFrame_val (q : Z4) (j : Coloured.Colour) (z : stablePlane) :
    (returnFrame q j z : R4) =
      proj q + proj (wordShift (word [j])) + (H^[(word [j]).length]) (z : R4) := by
  change proj q + (wordHomeomorph (word [j]) z : R4) = _
  rw [wordHomeomorph_formula,add_assoc]

def returnOverlap (c : Fin 37) (j : Coloured.Colour) : Set stablePlane :=
  {x | (x : R4) ∈ originalTile ∧
    (x : R4) - proj (Coloured.Kernel.carryVector c) ∈ Coloured.tile j}

theorem returnOverlap_zero (c : Fin 37) : returnOverlap c 0 = mixedOverlap c := rfl

theorem returnOverlap_whole_colours (c : Fin 37) (j : Coloured.Colour) :
    returnOverlap c j = ⋃ i : Coloured.Colour, planePair i c j := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    rw [←Coloured.tiles_cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,hy⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨Coloured.tile_subset i hi.1,hi.2⟩

theorem returnFrame_tile (q : Z4) (j : Coloured.Colour) :
    returnFrame q j '' planeTranslate 0 =
      {x : stablePlane | (x : R4)-proj q ∈ Coloured.tile j} := by
  change (fun z => planeVectorTranslation ⟨proj q,total_P _⟩
    (wordHomeomorph (word [j]) z)) '' planeTranslate 0 = _
  rw [←image_image,←planeCell_eq_homeomorph_image,return_cell_colour]
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    have hv : proj q + (y : R4) = (x : R4) := congrArg Subtype.val he
    change (x : R4)-proj q ∈ Coloured.tile j
    rw [←hv,add_sub_cancel_left]
    exact hy
  · intro hx
    let y : stablePlane := ⟨(x : R4)-proj q,stable_difference x.property (total_P _)⟩
    refine ⟨y,hx,?_⟩
    apply Subtype.ext
    change proj q + ((x : R4)-proj q) = (x : R4)
    abel

theorem word_return_frame (short long : PairWord) (q : Z4) (j : Coloured.Colour)
    (hl : long.length = short.length + (word [j]).length)
    (hs : wordShift long = wordShift short +
      (integerM^[short.length]) (q+wordShift (word [j]))) (z : stablePlane) :
    wordHomeomorph long z = wordHomeomorph short (returnFrame q j z) := by
  apply Subtype.ext
  rw [wordHomeomorph_formula,wordHomeomorph_formula,returnFrame_val,hs,hl]
  rw [proj_add,←iterate_proj,proj_add,Function.iterate_add_apply]
  simp only [iterate_add,add_assoc]

theorem whole_return_contact (short long : OriginalStopping.Blocks)
    (c : Fin 37) (j : Coloured.Colour)
    (hl : (word long).length = (word short).length + (word [j]).length)
    (hs : wordShift (word long) = wordShift (word short) +
      (integerM^[(word short).length])
        (Coloured.Kernel.carryVector c+wordShift (word [j]))) :
    planeCell short ∩ planeCell long =
      wordHomeomorph (word short) '' returnOverlap c j := by
  have hlong : planeCell long = wordHomeomorph (word short) ''
      (returnFrame (Coloured.Kernel.carryVector c) j '' planeTranslate 0) := by
    rw [planeCell_eq_homeomorph_image long,image_image]
    exact image_congr (fun z _ => word_return_frame _ _ _ _ hl hs z)
  rw [planeCell_eq_homeomorph_image short,hlong,←Set.image_inter (wordHomeomorph (word short)).injective,
    returnFrame_tile]
  congr 1
  ext x
  change ((x : R4) ∈ translatedTile 0 ∧ _) ↔ _
  rw [translatedTile_zero]
  rfl

theorem returnOverlap_empty (c : Fin 37) (j : Coloured.Colour)
    (hr : ∀ i : Coloured.Colour, 0 < Coloured.Kernel.rank (i,c,j)) :
    returnOverlap c j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [returnOverlap_whole_colours] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  change (x : R4) ∈ Coloured.pairSet (Coloured.Kernel.state (i,c,j)) at hi
  rw [Coloured.Kernel.pair_empty_of_rank_pos _ (hr i)] at hi
  exact hi.elim

theorem equal_prefix_contact_empty (left right : OriginalStopping.Blocks) (w : PairWord)
    (hleft : ∀ d : Digits, prefixLeft w d = prefixRight (word left) d)
    (hright : ∀ d : Digits, prefixRight w d = prefixRight (word right) d)
    (hcarry : wordCarry 0 w ∉ binaryCarries) :
    planeCell left ∩ planeCell right = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨d,_,hd⟩,⟨e,_,he⟩⟩
  apply hcarry
  apply carry_mem_of_equal_prefixed_codes w d e
  rw [hleft,hright,hd,he]

end RauzyN4.R148FullReturnContactNormalization
