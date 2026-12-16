import RauzyN4.ReversingZipperCurve

/-! Four genuine arcs glued cyclically give an actual circle homeomorphism.
The hypothesis controls the complete half-open images, not an abstract nerve. -/
noncomputable section
open Set Topology
namespace RauzyN4.FourArcCircle
open ReversingZipper
set_option maxHeartbeats 2000000

variable {E : Type*} [TopologicalSpace E] [T2Space E]
def next (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4,by omega⟩

structure Data (E : Type*) [TopologicalSpace E] where
  arc : Fin 4 → C(Interval,E)
  seam : ∀ i,arc i rightEnd=arc (next i) leftEnd
  separate : ∀ i j (t u : Interval), t ≠ rightEnd → u ≠ rightEnd →
    arc i t=arc j u → i=j ∧ t=u

variable (D : Data E)

def piece (i : Fin 4) (t : ℝ) : E := D.arc i (clamp (t-i.val))
def traverse (t : ℝ) : E := if t≤1 then piece D 0 t else
  if t≤2 then piece D 1 t else if t≤3 then piece D 2 t else piece D 3 t

theorem piece_continuous (i : Fin 4) : Continuous (piece D i) :=
  (D.arc i).continuous.comp (continuous_clamp.comp (continuous_id.sub continuous_const))

theorem traverse_continuous : Continuous (traverse D) := by
  have h23 : Continuous (fun t : ℝ => if t≤3 then piece D 2 t else piece D 3 t) := by
    apply Continuous.if_le (piece_continuous D 2) (piece_continuous D 3) continuous_id continuous_const
    intro t ht
    dsimp at ht
    subst t
    have h := D.seam 2
    norm_num [piece,next] at h ⊢
    exact h
  have h12 : Continuous (fun t : ℝ => if t≤2 then piece D 1 t else
      if t≤3 then piece D 2 t else piece D 3 t) := by
    apply Continuous.if_le (piece_continuous D 1) h23 continuous_id continuous_const
    intro t ht
    dsimp at ht
    subst t
    have h := D.seam 1
    norm_num [piece,next] at h ⊢
    exact h
  apply Continuous.if_le (piece_continuous D 0) h12 continuous_id continuous_const
  intro t ht
  dsimp at ht
  subst t
  simpa [piece,next] using D.seam 0

theorem traverse_left : traverse D 0=D.arc 0 leftEnd := by simp [traverse,piece]
theorem traverse_right : traverse D 4=D.arc 0 leftEnd := by
  have h := D.seam 3
  norm_num [traverse,piece,next] at h ⊢
  exact h

theorem traverse_piece (i : Fin 4) (t : Interval) :
    traverse D ((i : ℝ)+(t : ℝ))=D.arc i t := by
  have he : ∀ j : Fin 4,clamp ((j : ℝ)+(t : ℝ)-j.val)=t := by
    intro j
    have hx : (j : ℝ)+(t : ℝ)-j.val=(t : ℝ) := by ring
    rw [hx,clamp_coe]
  have hb0 := t.property.1
  have hb1 := t.property.2
  fin_cases i
  · norm_num only [Fin.val_zero,Nat.cast_zero,zero_add]
    change traverse D (t : ℝ)=D.arc 0 t
    rw [traverse,if_pos (by linarith)]
    simpa only [piece,Fin.val_zero,Nat.cast_zero,zero_add] using congrArg (D.arc 0) (he 0)
  · norm_num only [Fin.val_one,Nat.cast_one]
    change traverse D (1+(t : ℝ))=D.arc 1 t
    by_cases hz : (t : ℝ)=0
    · have ht : t=leftEnd := Subtype.ext hz
      rw [ht]
      have h := D.seam 0
      norm_num [traverse,piece,next,leftEnd] at h ⊢
      exact h
    · have hp : 0<(t : ℝ) := lt_of_le_of_ne hb0 (Ne.symm hz)
      rw [traverse,if_neg (by linarith),if_pos (by linarith)]
      simpa only [piece,Fin.val_one,Nat.cast_one] using congrArg (D.arc 1) (he 1)
  · change traverse D (2+(t : ℝ))=D.arc 2 t
    by_cases hz : (t : ℝ)=0
    · have ht : t=leftEnd := Subtype.ext hz
      rw [ht]
      have h := D.seam 1
      norm_num [traverse,piece,next,leftEnd] at h ⊢
      exact h
    · have hp : 0<(t : ℝ) := lt_of_le_of_ne hb0 (Ne.symm hz)
      rw [traverse,if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
      exact congrArg (D.arc 2) (he 2)
  · change traverse D (3+(t : ℝ))=D.arc 3 t
    by_cases hz : (t : ℝ)=0
    · have ht : t=leftEnd := Subtype.ext hz
      rw [ht]
      have h := D.seam 2
      norm_num [traverse,piece,next,leftEnd] at h ⊢
      exact h
    · have hp : 0<(t : ℝ) := lt_of_le_of_ne hb0 (Ne.symm hz)
      rw [traverse,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
      exact congrArg (D.arc 3) (he 3)

theorem halfOpen_decompose {t : ℝ} (ht : t ∈ Ico (0:ℝ) 4) :
    ∃ i : Fin 4,∃ u : Interval,u ≠ rightEnd ∧ t=(i : ℝ)+(u : ℝ) := by
  have make (i : Fin 4) (hl : (i : ℝ)≤t) (hu : t<(i : ℝ)+1) :
      ∃ u : Interval,u ≠ rightEnd ∧ t=(i : ℝ)+(u : ℝ) := by
    refine ⟨⟨t-i,by constructor <;> linarith⟩,?_,?_⟩
    · intro he
      have hh := congrArg Subtype.val he
      change t-(i : ℝ)=1 at hh
      linarith
    · dsimp
      ring
  by_cases h1 : t<1
  · exact ⟨0,make 0 (by simpa using ht.1) (by simpa using h1)⟩
  · by_cases h2 : t<2
    · exact ⟨1,make 1 (by simpa using le_of_not_gt h1) (by norm_num; exact h2)⟩
    · by_cases h3 : t<3
      · exact ⟨2,make 2 (by norm_num; linarith) (by norm_num; exact h3)⟩
      · exact ⟨3,make 3 (by norm_num; linarith) (by norm_num; exact ht.2)⟩

theorem traverse_injective : Set.InjOn (traverse D) (Ico (0:ℝ) 4) := by
  intro t ht u hu he
  obtain ⟨i,a,ha,hia⟩ := halfOpen_decompose ht
  obtain ⟨j,b,hb,hjb⟩ := halfOpen_decompose hu
  rw [hia,hjb,traverse_piece,traverse_piece] at he
  obtain ⟨hij,hab⟩ := D.separate i j a b ha hb he
  rw [hia,hjb,hij,hab]

def carrier : Set E := ⋃ i : Fin 4,Set.range (D.arc i)

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

def parameterization (t : AddCircle (4:ℝ)) : E := AddCircle.liftIco 4 0 (traverse D) t

theorem parameterization_continuous : Continuous (parameterization D) := by
  apply AddCircle.liftIco_continuous
  · simpa only [zero_add,traverse_left,traverse_right]
  · exact (traverse_continuous D).continuousOn

theorem parameterization_injective : Function.Injective (parameterization D) := by
  intro t u he
  apply (AddCircle.equivIco (4:ℝ) 0).injective
  apply Subtype.ext
  apply traverse_injective D (by simpa using ((AddCircle.equivIco (4:ℝ) 0) t).property)
    (by simpa using ((AddCircle.equivIco (4:ℝ) 0) u).property)
  exact he

theorem carrier_image : Set.range (parameterization D)=carrier D := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    let u := (AddCircle.equivIco (4:ℝ) 0) t
    have hu : (u : ℝ) ∈ Ico (0:ℝ) 4 := by simpa using u.property
    obtain ⟨i,a,ha,he⟩ := halfOpen_decompose hu
    change traverse D (u : ℝ) ∈ carrier D
    rw [he,traverse_piece]
    exact mem_iUnion.mpr ⟨i,a,rfl⟩
  · intro hz
    obtain ⟨i,t,ht⟩ := mem_iUnion.mp hz
    have interior_parameter (j : Fin 4) (a : Interval) (ha : a ≠ rightEnd) :
        D.arc j a ∈ Set.range (parameterization D) := by
      have ha1 : (a : ℝ)<1 := by
        apply lt_of_le_of_ne a.property.2
        intro h
        exact ha (Subtype.ext h)
      have hj0 : (0:ℝ) ≤ j := by positivity
      have hj3 : (j:ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
      let b : Ico (0:ℝ) (0+4) := ⟨(j : ℝ)+(a : ℝ),by constructor <;> linarith [a.property.1]⟩
      refine ⟨(AddCircle.equivIco (4:ℝ) 0).symm b,?_⟩
      change traverse D ((AddCircle.equivIco (4:ℝ) 0) ((AddCircle.equivIco (4:ℝ) 0).symm b) : ℝ)=_
      rw [Equiv.apply_symm_apply]
      exact traverse_piece D j a
    by_cases he : t=rightEnd
    · rw [← ht,he,D.seam]
      exact interior_parameter (next i) leftEnd (by intro h; have hh := congrArg Subtype.val h; norm_num [leftEnd,rightEnd] at hh)
    · rw [← ht]
      exact interior_parameter i t he

def carrierMap : AddCircle (4:ℝ) → carrier D :=
  fun t => ⟨parameterization D t,(carrier_image D) ▸ Set.mem_range_self t⟩

theorem carrierMap_continuous : Continuous (carrierMap D) :=
  (parameterization_continuous D).subtype_mk _

theorem carrierMap_bijective : Function.Bijective (carrierMap D) := by
  constructor
  · intro t u h
    exact parameterization_injective D (congrArg Subtype.val h)
  · rintro ⟨z,hz⟩
    rw [← carrier_image D] at hz
    obtain ⟨t,ht⟩ := hz
    exact ⟨t,Subtype.ext ht⟩

/-- A standard circle, not just a cyclic intersection graph. -/
def homeomorph : Circle ≃ₜ carrier D :=
  (AddCircle.homeomorphCircle (T := 4) (by norm_num)).symm.trans
    (Equiv.toHomeomorphOfContinuousClosed
      (Equiv.ofBijective (carrierMap D) (carrierMap_bijective D))
      (carrierMap_continuous D) (carrierMap_continuous D).isClosedMap)

end RauzyN4.FourArcCircle
