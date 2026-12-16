import RauzyN4.VariableZipperFixedPoint

/-! Exact closed parameter subintervals for the variable-arity zipper.
Endpoint parameters agree on both sides; no half-open gaps are omitted. -/
noncomputable section
open Set
namespace RauzyN4.VariableZipper
open ReversingZipper
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : Data S)

theorem signed_involution (b : Bool) (t : Interval) : signed b (signed b t)=t := by
  cases b
  · rfl
  · exact flip_flip t

theorem signed_distance (b : Bool) (t u : Interval) :
    |(signed b t:ℝ)-(signed b u:ℝ)|=|(t:ℝ)-(u:ℝ)| := by
  cases b
  · rfl
  · change |(1-(t:ℝ))-(1-(u:ℝ))|=|(t:ℝ)-(u:ℝ)|
    have he : (1-(t:ℝ))-(1-(u:ℝ))=-((t:ℝ)-(u:ℝ)) := by ring
    rw [he,abs_neg]

def embed (s : S) (j : Fin 3) (hj : j.val ≤ (D.lastIndex s).val) (t : Interval) : Interval :=
  ⟨((j:ℝ)+(t:ℝ))/denom D s,by
    have hd := denom_pos D s
    have hjR : (j:ℝ)+1 ≤ denom D s := by unfold denom; exact_mod_cast Nat.add_le_add_right hj 1
    have hj0 : (0:ℝ) ≤ j := by positivity
    constructor
    · exact div_nonneg (add_nonneg hj0 t.property.1) hd.le
    · apply (div_le_one hd).mpr
      linarith [t.property.2]⟩

theorem stretch_embed (s : S) (j : Fin 3) (hj : j.val ≤ (D.lastIndex s).val) (t : Interval) :
    stretch D s j (embed D s j hj t)=t := by
  change clamp (denom D s*(((j:ℝ)+(t:ℝ))/denom D s)-(j:ℝ))=t
  have hd := (denom_pos D s).ne'
  have he : denom D s*(((j:ℝ)+(t:ℝ))/denom D s)-(j:ℝ)=(t:ℝ) := by field_simp; ring
  rw [he,clamp_coe]

theorem select_valid (s : S) (t : Interval) : (select D s t).val ≤ (D.lastIndex s).val := by
  have hd := denom_pos D s
  have ht0 := t.property.1
  have ht1 := t.property.2
  unfold select
  split_ifs with h0 h1
  · exact Nat.zero_le _
  · by_contra hh
    have hi : (D.lastIndex s).val=0 := by omega
    have hden : denom D s=1 := by simp [denom,hi]
    exact h0 (by simpa [hden] using ht1)
  · by_contra hh
    have hi : (D.lastIndex s).val≤1 := by omega
    have hden : denom D s≤2 := by unfold denom; exact_mod_cast (show (D.lastIndex s).val+1≤2 by omega)
    apply h1
    apply (le_div_iff₀ hd).mpr
    nlinarith

theorem selected_coordinate_bounds (s : S) (t : Interval) :
    0 ≤ denom D s*(t:ℝ)-(select D s t:ℝ) ∧
    denom D s*(t:ℝ)-(select D s t:ℝ) ≤ 1 := by
  have hd := denom_pos D s
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hden : denom D s≤3 := by
    have h := (D.lastIndex s).isLt
    unfold denom
    exact_mod_cast (show (D.lastIndex s).val+1≤3 by omega)
  unfold select
  split_ifs with h0 h1
  · have h := (le_div_iff₀ hd).mp h0
    norm_num only [Fin.val_zero,Nat.cast_zero,sub_zero]
    exact ⟨mul_nonneg hd.le ht0,by nlinarith⟩
  · have hl := (div_lt_iff₀ hd).mp (lt_of_not_ge h0)
    have hu := (le_div_iff₀ hd).mp h1
    norm_num only [Fin.val_one,Nat.cast_one]
    constructor <;> nlinarith
  · have hl := (div_lt_iff₀ hd).mp (lt_of_not_ge h1)
    change 0 ≤ denom D s*(t:ℝ)-2 ∧ denom D s*(t:ℝ)-2 ≤ 1
    constructor <;> nlinarith

theorem selected_coordinate (s : S) (t : Interval) :
    denom D s*(t:ℝ)=(select D s t:ℝ)+(stretch D s (select D s t) t:ℝ) := by
  let u : Interval := ⟨denom D s*(t:ℝ)-(select D s t:ℝ),selected_coordinate_bounds D s t⟩
  have hu : (stretch D s (select D s t) t:ℝ)=(u:ℝ) := congrArg Subtype.val (clamp_coe u)
  rw [hu]
  dsimp only [u]
  ring

theorem curve_assemble (s : S) (t : Interval) : curve D s t=assemble D (fixedFamily D) s t := by
  have h := congrArg (fun f : CurveSpace D => f.val s t) (fixedFamily_one_step D)
  exact h.symm

theorem assemble_embed (f : CurveSpace D) (s : S) (j : Fin 3)
    (hj : j.val ≤ (D.lastIndex s).val) (t : Interval) :
    assemble D f s (embed D s j hj t)=
      branchAffine (D.label s j) (f.val (D.target s j) (signed (D.reverse s j) t)) := by
  have hd := denom_pos D s
  have ht0 := t.property.1
  have ht1 := t.property.2
  have one (u : ℝ) : (embed D s j hj t:ℝ) ≤ u/denom D s ↔ (j:ℝ)+(t:ℝ) ≤ u := by
    exact div_le_div_iff_of_pos_right hd
  have hjcases : j=0 ∨ j=1 ∨ j=2 := by fin_cases j <;> decide
  rcases hjcases with rfl|rfl|rfl
  · rw [assemble,if_pos (by apply (one 1).mpr; norm_num; exact ht1),piece,stretch_embed]
  · by_cases htz : t=leftEnd
    · subst t
      rw [assemble,if_pos (by apply (one 1).mpr; norm_num [leftEnd]),piece]
      have hs : stretch D s 0 (embed D s 1 hj leftEnd)=rightEnd := by
        unfold stretch embed
        have he : denom D s*((1:ℝ)/denom D s)=1 := by field_simp
        norm_num only [leftEnd,Fin.val_one,Nat.cast_one,Fin.val_zero,Nat.cast_zero,add_zero,sub_zero]
        rw [he,clamp_right]
      rw [hs,signed_right_value,signed_left_value]
      exact D.seam s 0
    · have htpos : 0<(t:ℝ) := lt_of_le_of_ne ht0 (by intro h; exact htz (Subtype.ext h.symm))
      rw [assemble,if_neg (by intro h; have hh := (one 1).mp h; norm_num at hh; linarith),
        if_pos (by apply (one 2).mpr; norm_num; linarith),piece,stretch_embed]
  · by_cases htz : t=leftEnd
    · subst t
      rw [assemble,if_neg (by intro h; have hh := (one 1).mp h; norm_num [leftEnd] at hh),
        if_pos (by apply (one 2).mpr; norm_num [leftEnd]),piece]
      have hs : stretch D s 1 (embed D s 2 hj leftEnd)=rightEnd := by
        unfold stretch embed
        have he : denom D s*((2:ℝ)/denom D s)=2 := by field_simp
        norm_num only [leftEnd,Fin.reduceFinMk,Fin.val_ofNat,Nat.cast_ofNat,Fin.val_one,Nat.cast_one,add_zero]
        change clamp (denom D s*((2:ℝ)/denom D s)-1)=rightEnd
        rw [he]
        norm_num
      rw [hs,signed_right_value,signed_left_value]
      exact D.seam s 1
    · have htpos : 0<(t:ℝ) := lt_of_le_of_ne ht0 (by intro h; exact htz (Subtype.ext h.symm))
      rw [assemble,if_neg (by intro h; have hh := (one 1).mp h; norm_num at hh; linarith),
        if_neg (by intro h; have hh := (one 2).mp h; norm_num at hh; linarith),piece,stretch_embed]

theorem curve_embed (s : S) (j : Fin 3) (hj : j.val ≤ (D.lastIndex s).val) (t : Interval) :
    curve D s (embed D s j hj t)=
      branchAffine (D.label s j) (curve D (D.target s j) (signed (D.reverse s j) t)) := by
  rw [curve_assemble,assemble_embed]
  rfl

theorem range_graph (s : S) : range (curve D s)=⋃ j : Fin 3,⋃ (_ : j.val ≤ (D.lastIndex s).val),
    branchAffine (D.label s j) '' range (curve D (D.target s j)) := by
  apply Set.Subset.antisymm
  · rintro x ⟨t,rfl⟩
    exact mem_iUnion₂.mpr ⟨select D s t,select_valid D s t,
      curve D (D.target s (select D s t)) (nextParameter D s t),⟨nextParameter D s t,rfl⟩,(curve_selected D s t).symm⟩
  · intro x hx
    obtain ⟨j,hj,y,⟨t,rfl⟩,rfl⟩ := mem_iUnion₂.mp hx
    refine ⟨embed D s j hj (signed (D.reverse s j) t),?_⟩
    rw [curve_embed,signed_involution]

end RauzyN4.VariableZipper
