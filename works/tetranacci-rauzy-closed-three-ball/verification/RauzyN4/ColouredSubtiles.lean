import RauzyN4.ProjectedFamilies

/-! The seven original coloured returnDigits edges, attached to the unchanged
no-1111 tile. Colours 0,1,2,3 correspond to historical colours 1,2,3,4. -/
noncomputable section
open Set
namespace RauzyN4.Coloured
set_option maxHeartbeats 3000000

abbrev Colour := Fin 4

def returnDigits : ℕ → Digits → Digits
  | 0,d => cons false d
  | n+1,d => cons true (returnDigits n d)

def returnMap : ℕ → R4 → R4
  | 0,x => H x
  | n+1,x => v+H (returnMap n x)

theorem code_prefix (n : ℕ) (d : Digits) : originalCode (returnDigits n d)=returnMap n (originalCode d) := by
  induction n with
  | zero => simp [returnDigits,returnMap,code_cons]
  | succ n ih => simp [returnDigits,returnMap,code_cons,ih]

theorem prefix_admissible (i : Colour) {d : Digits} (hd : Admissible d) : Admissible (returnDigits i.val d) := by
  fin_cases i <;> simpa only [returnDigits,admissible_cons_false_iff,admissible_cons10_iff,
    admissible_cons110_iff,admissible_cons1110_iff] using hd

def tile (i : Colour) : Set R4 := returnMap i.val '' originalTile

theorem tile_codes (i : Colour) (x : R4) :
    x ∈ tile i ↔ ∃ d : Digits,Admissible d ∧ originalCode (returnDigits i.val d)=x := by
  constructor
  · rintro ⟨y,⟨d,hd,rfl⟩,hx⟩
    exact ⟨d,hd,(code_prefix i.val d).trans hx⟩
  · rintro ⟨d,hd,hx⟩
    exact ⟨originalCode d,⟨d,hd,rfl⟩,(code_prefix i.val d).symm.trans hx⟩

theorem tile_subset (i : Colour) : tile i ⊆ originalTile := by
  intro x hx
  obtain ⟨d,hd,he⟩ := (tile_codes i x).mp hx
  exact ⟨returnDigits i.val d,prefix_admissible i hd,he⟩

theorem returnMap_continuous (n : ℕ) : Continuous (returnMap n) := by
  induction n with
  | zero => exact continuous_H
  | succ n ih => exact continuous_const.add (continuous_H.comp ih)

theorem tile_compact (i : Colour) : IsCompact (tile i) :=
  originalTile_isCompact.image (returnMap_continuous i.val)

theorem tile_nonempty (i : Colour) : (tile i).Nonempty := ⟨returnMap i.val 0,0,zero_mem_tile,rfl⟩

theorem tiles_cover : (⋃ i : Colour,tile i)=originalTile := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact tile_subset i hi
  · intro x hx
    rw [originalTile_selfSimilarity] at hx
    rcases hx with ((h|h)|h)|h
    · exact mem_iUnion.mpr ⟨0,h⟩
    · exact mem_iUnion.mpr ⟨1,h⟩
    · exact mem_iUnion.mpr ⟨2,h⟩
    · exact mem_iUnion.mpr ⟨3,h⟩

def edgeSource : Fin 7 → Colour := ![0,0,0,0,1,2,3]
def edgeTarget : Fin 7 → Colour := ![0,1,2,3,0,1,2]
def edgeDigit : Fin 7 → Bool := ![false,false,false,false,true,true,true]

theorem edge_classification : ∀ e : Fin 7,
    (edgeSource e=0 ∧ edgeDigit e=false) ∨
    ((edgeSource e).val=(edgeTarget e).val+1 ∧ edgeDigit e=true) := by decide

theorem seven_edge_equation (i : Colour) :
    tile i=⋃ e : Fin 7,⋃ (_ : edgeSource e=i),digitMap (edgeDigit e) '' tile (edgeTarget e) := by
  have h0 : tile (0:Colour)=⋃ j : Colour,digitMap false '' tile j := by
    have he : digitMap false=H := by funext x; simp only [digitMap,Bool.false_eq_true,ite_false,zero_smul,zero_add]
    rw [he,← image_iUnion,tiles_cover]
    rfl
  have h1 : tile (1:Colour)=digitMap true '' tile 0 := by
    simp [tile,returnMap,digitMap,image_image]
  have h2 : tile (2:Colour)=digitMap true '' tile 1 := by
    simp [tile,returnMap,digitMap,image_image]
  have h3 : tile (3:Colour)=digitMap true '' tile 2 := by
    simp [tile,returnMap,digitMap,image_image]
  fin_cases i
  · change tile (0:Colour)=_
    rw [h0]
    ext x
    simp [Fin.exists_fin_succ,edgeSource,edgeTarget,edgeDigit]
  · change tile (1:Colour)=_
    rw [h1]
    ext x
    simp [Fin.exists_fin_succ,edgeSource,edgeTarget,edgeDigit]
  · change tile (2:Colour)=_
    rw [h2]
    ext x
    simp [Fin.exists_fin_succ,edgeSource,edgeTarget,edgeDigit]
  · change tile (3:Colour)=_
    rw [h3]
    ext x
    simp [Fin.exists_fin_succ,edgeSource,edgeTarget,edgeDigit]

theorem edge_image_subset (e : Fin 7) : digitMap (edgeDigit e) '' tile (edgeTarget e) ⊆ tile (edgeSource e) := by
  intro x hx
  rw [seven_edge_equation]
  exact mem_iUnion₂.mpr ⟨e,rfl,hx⟩

theorem edge_preimage {i : Colour} {x : R4} (hx : x ∈ tile i) :
    ∃ e : Fin 7,edgeSource e=i ∧ ∃ y ∈ tile (edgeTarget e),digitMap (edgeDigit e) y=x := by
  rw [seven_edge_equation] at hx
  obtain ⟨e,he,y,hy,hxy⟩ := mem_iUnion₂.mp hx
  exact ⟨e,he,y,hy,hxy⟩

/-- The entire infinite edge path satisfies the forbidden-word rule. -/
theorem infinite_edge_path_admissible (c : ℕ → Colour) (e : ℕ → Fin 7)
    (hs : ∀ n,edgeSource (e n)=c n) (ht : ∀ n,edgeTarget (e n)=c (n+1)) :
    Admissible (fun n => edgeDigit (e n)) := by
  have dropColour (n : ℕ) (h : edgeDigit (e n)=true) : (c n).val=(c (n+1)).val+1 := by
    rcases edge_classification (e n) with h0|h1
    · rw [h0.2] at h
      contradiction
    · simpa only [hs,ht] using h1.1
  intro n h0 h1 h2
  cases h3 : edgeDigit (e (n+3))
  · exact h3
  · have d0 := dropColour n h0
    have d1 : (c (n+1)).val=(c (n+2)).val+1 := by simpa [Nat.add_assoc] using dropColour (n+1) h1
    have d2 : (c (n+2)).val=(c (n+3)).val+1 := by simpa [Nat.add_assoc] using dropColour (n+2) h2
    have d3 : (c (n+3)).val=(c (n+4)).val+1 := by simpa [Nat.add_assoc] using dropColour (n+3) h3
    have hn := (c n).isLt
    omega

end RauzyN4.Coloured
