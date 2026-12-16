import RauzyN4.OriginalNerveCertificates
import Mathlib.Data.Finset.Card

/-! Exact translation between bounded subset masks, positional slots and
whole original subfamilies. It preserves repeated positions, so cardinality
is never inferred merely from distinct geometric images. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.SlotMasks
open Faces
set_option maxHeartbeats 5000000
abbrev Slot := Fin 13

theorem bit_index_lt {m n i : ℕ} (hm : m < 2^n) (hi : m.testBit i=true) : i<n := by
  by_contra h
  have hn : n ≤ i := Nat.le_of_not_gt h
  have hp : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) hn
  have hf := Nat.testBit_eq_false_of_lt (hm.trans_le hp)
  rw [hf] at hi
  contradiction

theorem mem_select_iff (L : Cells) (m : ℕ) (c : Cell) :
    c∈select L m ↔ ∃ (i : ℕ) (hi : i<L.length),L[i]=c ∧ m.testBit i=true := by
  induction L generalizing m with
  | nil => simp [select]
  | cons a L ih =>
    constructor
    · intro hc
      by_cases h0 : m.testBit 0=true
      · simp only [select,h0,ite_true] at hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact ⟨0,by simp,rfl,h0⟩
        · obtain ⟨i,hi,hic,hbit⟩ := (ih (m/2)).mp hc
          refine ⟨i+1,by simp;omega,?_,?_⟩
          · simpa using hic
          · simpa only [Nat.testBit_div_two] using hbit
      · simp only [select,h0,ite_false] at hc
        obtain ⟨i,hi,hic,hbit⟩ := (ih (m/2)).mp hc
        refine ⟨i+1,by simp;omega,?_,?_⟩
        · simpa using hic
        · simpa only [Nat.testBit_div_two] using hbit
    · rintro ⟨i,hi,hic,hbit⟩
      cases i with
      | zero =>
        have hc : a=c := hic
        rw [select,if_pos hbit]
        exact List.mem_cons.mpr (Or.inl hc.symm)
      | succ i =>
        have hi' : i<L.length := by simpa using hi
        have hic' : L[i]=c := by simpa using hic
        have hbit' : (m/2).testBit i=true := by simpa only [Nat.testBit_div_two] using hbit
        have hc := (ih (m/2)).mpr ⟨i,hi',hic',hbit'⟩
        simp only [select]
        split_ifs
        · exact List.mem_cons_of_mem a hc
        · exact hc

def selectedIndices (n m : ℕ) : List ℕ := (List.range n).filter (fun i => m.testBit i)

theorem select_length (L : Cells) (m : ℕ) : (select L m).length=(selectedIndices L.length m).length := by
  induction L generalizing m with
  | nil => rfl
  | cons a L ih =>
    have he : ((List.range L.length).map Nat.succ).filter (fun i => m.testBit i)=
        ((List.range L.length).filter (fun i => (m/2).testBit i)).map Nat.succ := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro i hi
      exact (Nat.testBit_div_two m i).symm
    simp only [select,List.length_cons,selectedIndices,List.range_succ_eq_map,List.filter_cons]
    rw [he]
    by_cases h0 : m.testBit 0=true
    · simp only [h0,ite_true,List.length_cons,List.length_map]
      exact congrArg (fun n => n+1) (ih (m/2))
    · simp only [h0,Bool.false_eq_true,ite_false,List.length_map]
      exact ih (m/2)

theorem positions_image (n m : ℕ) (hn : n≤13) (hm : m < 2^n) :
    (Nerves.positions m).image Fin.val=(selectedIndices n m).toFinset := by
  ext i
  simp only [Finset.mem_image,List.mem_toFinset,selectedIndices,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hb : m.testBit v.val=true := (Finset.mem_filter.mp hv).2
    exact ⟨bit_index_lt hm hb,hb⟩
  · rintro ⟨hi,hbit⟩
    exact ⟨⟨i,hi.trans_le hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbit⟩,rfl⟩

theorem positions_card (L : Cells) (hL : L.length≤13) (m : ℕ) (hm : m < 2^L.length) :
    (Nerves.positions m).card=(select L m).length := by
  rw [select_length]
  have hn : (selectedIndices L.length m).Nodup := (List.nodup_range (n := L.length)).filter _
  have he := positions_image L.length m hL hm
  have hh := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup hn] at hh
  exact hh

def encodePositions (s : Finset Slot) : ℕ := packed (s.toList.map Fin.val)

theorem encode_bit (s : Finset Slot) (i : ℕ) :
    (encodePositions s).testBit i=true ↔ ∃ v∈s,v.val=i := by
  rw [encodePositions,packed_mem,List.mem_map]
  simp only [Finset.mem_toList]

theorem positions_encode (s : Finset Slot) : Nerves.positions (encodePositions s)=s := by
  ext v
  simp only [Nerves.positions,Finset.mem_filter,Finset.mem_univ,true_and,encode_bit]
  constructor
  · rintro ⟨w,hw,hv⟩
    have he : w=v := Fin.ext hv
    simpa only [he] using hw
  · intro hv
    exact ⟨v,hv,rfl⟩

theorem packed_bound (L : List ℕ) (n : ℕ) (hn : ∀ i∈L,i<n) : packed L < 2^n := by
  induction L with
  | nil => simp [packed]
  | cons a L ih =>
    apply Nat.or_lt_two_pow
    · exact Nat.pow_lt_pow_right (by decide) (hn a List.mem_cons_self)
    · exact ih (fun i hi => hn i (List.mem_cons_of_mem _ hi))

theorem encode_bound (s : Finset Slot) (n : ℕ) (hn : ∀ v∈s,v.val<n) : encodePositions s < 2^n := by
  apply packed_bound
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  exact hn v (Finset.mem_toList.mp hv)

theorem encode_pos {s : Finset Slot} (hs : s.Nonempty) : 0 < encodePositions s := by
  obtain ⟨v,hv⟩ := hs
  have hb := (encode_bit s v.val).mpr ⟨v,hv,rfl⟩
  by_contra h
  have he : encodePositions s=0 := by omega
  simp [he] at hb

end RauzyN4.Coloured.Common.Cofaces.SlotMasks
