import RauzyN4.PrincipalArc

/-! Transporting the proved original principal arc through exact affine
identities and complementary addresses. No target arc is assumed. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 4000000

def compactImageHomeomorph {A : Set R4} (hA : IsCompact A) (f : R4 → R4)
    (hf : Continuous f) (hinj : Set.InjOn f A) : A ≃ₜ f '' A := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let g : A → f '' A := fun x => ⟨f x,⟨x,x.property,rfl⟩⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective g := by
    constructor
    · intro x y he
      apply Subtype.ext
      exact hinj x.property y.property (congrArg Subtype.val he)
    · rintro ⟨z,x,hx,hxz⟩
      exact ⟨⟨x,hx⟩,Subtype.ext hxz⟩
  exact Equiv.toHomeomorphOfContinuousClosed (Equiv.ofBijective g hbij) hg hg.isClosedMap

theorem compactImageHomeomorph_apply {A : Set R4} (hA : IsCompact A) (f : R4 → R4)
    (hf : Continuous f) (hinj : Set.InjOn f A) (x : A) :
    (compactImageHomeomorph hA f hf hinj x : R4)=f x := rfl

def atlasBranchHomeomorph (s : Fin 44) (l : Z4) :
    atlasSet s ≃ₜ branchAffine l '' atlasSet s :=
  compactImageHomeomorph (atlasSet_isCompact s) (branchAffine l) (continuous_branchAffine l)
    ((branchAffine_injOn l).mono (atlasSet_subset_plane s))

def arcTransfer {s t : Fin 44} {l : Z4}
    (h : ReversingZipper.Interval ≃ₜ atlasSet t) (he : atlasSet s=branchAffine l '' atlasSet t) :
    ReversingZipper.Interval ≃ₜ atlasSet s :=
  h.trans ((atlasBranchHomeomorph t l).trans (Homeomorph.setCongr he.symm))

theorem arcTransfer_apply {s t : Fin 44} {l : Z4}
    (h : ReversingZipper.Interval ≃ₜ atlasSet t) (he : atlasSet s=branchAffine l '' atlasSet t)
    (u : ReversingZipper.Interval) : (arcTransfer h he u : R4)=branchAffine l (h u : R4) := rfl

def complementDigits (d : Digits) : Digits := fun n => !(d n)

theorem code_complement (d : Digits) :
    originalCode (complementDigits d)=originalCode (fun _ => true)-originalCode d := by
  have he (n : ℕ) : originalTerm (complementDigits d) n=originalTerm (fun _ => true) n-originalTerm d n := by
    cases h : d n <;> simp [originalTerm,complementDigits,h]
  simp only [originalCode,he]
  exact Summable.tsum_sub (summable_term _) (summable_term _)

theorem tile_complement_mem {x : R4} (hx : x ∈ originalTile) :
    originalCode (fun _ => true)-x ∈ originalTile := by
  obtain ⟨d,_,rfl⟩ := hx
  rw [← code_complement]
  exact binary_code_mem_tile _

def contactReflection (q : Z4) : R4 ≃ₜ R4 where
  toFun x := originalCode (fun _ => true)+proj q-x
  invFun x := originalCode (fun _ => true)+proj q-x
  left_inv x := sub_sub_cancel _ _
  right_inv x := sub_sub_cancel _ _
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

theorem contactReflection_mem {Q R : Positions} {q : Z4}
    (h : ∀ j : Fin 6,∃ i : Fin 6,R j=q-Q i)
    {x : R4} (hx : x ∈ familySet Q) : contactReflection q x ∈ familySet R := by
  intro j
  obtain ⟨i,hi⟩ := h j
  have ht := tile_complement_mem (hx i)
  change originalCode (fun _ => true)+proj q-x-proj (R j) ∈ originalTile
  rw [hi,proj_sub]
  have he : originalCode (fun _ => true)+proj q-x-(proj q-proj (Q i))=
    originalCode (fun _ => true)-(x-proj (Q i)) := by abel
  rwa [he]

theorem contactReflection_family {Q R : Positions} {q : Z4}
    (h : ∀ j : Fin 6,∃ i : Fin 6,R j=q-Q i)
    (h' : ∀ j : Fin 6,∃ i : Fin 6,Q j=q-R i) :
    contactReflection q '' familySet Q=familySet R := by
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,rfl⟩
    exact contactReflection_mem h hy
  · intro x hx
    refine ⟨contactReflection q x,contactReflection_mem h' hx,?_⟩
    exact sub_sub_cancel _ _

def principalReflectionShift : Z4 := ![0,1,0,-1]

theorem reflection_principal : contactReflection principalReflectionShift '' atlasSet 2=atlasSet 13 :=
  contactReflection_family (by decide) (by decide)

def intervalFlip : ReversingZipper.Interval ≃ₜ ReversingZipper.Interval where
  toFun := ReversingZipper.flip
  invFun := ReversingZipper.flip
  left_inv := ReversingZipper.flip_flip
  right_inv := ReversingZipper.flip_flip
  continuous_toFun := ReversingZipper.continuous_flip
  continuous_invFun := ReversingZipper.continuous_flip

def arc13 : ReversingZipper.Interval ≃ₜ atlasSet 13 :=
  intervalFlip.trans (principalArcHomeomorph.trans
    (((contactReflection principalReflectionShift).image (atlasSet 2)).trans
      (Homeomorph.setCongr reflection_principal)))

def arc9 : ReversingZipper.Interval ≃ₜ atlasSet 9 := arcTransfer principalArcHomeomorph atlas9_unary

def arc26 : ReversingZipper.Interval ≃ₜ atlasSet 26 := arcTransfer arc9 atlas26_unary

def arc17 : ReversingZipper.Interval ≃ₜ atlasSet 17 := arcTransfer arc26 atlas17_unary

def arc20 : ReversingZipper.Interval ≃ₜ atlasSet 20 := arcTransfer arc17 atlas20_unary

theorem atlas41_unary : atlasSet 41=branchAffine ![1,0,-1,0] '' atlasSet 13 :=
  atlas_single_edge 41 55 (by decide) (by decide)

theorem atlas35_unary : atlasSet 35=branchAffine ![1,-1,0,0] '' atlasSet 41 :=
  atlas_single_edge 35 48 (by decide) (by decide)

theorem atlas32_unary : atlasSet 32=branchAffine ![1,-1,0,0] '' atlasSet 35 :=
  atlas_single_edge 32 44 (by decide) (by decide)

theorem atlas8_unary : atlasSet 8=branchAffine ![1,-1,1,0] '' atlasSet 32 :=
  atlas_single_edge 8 13 (by decide) (by decide)

theorem atlas36_unary : atlasSet 36=branchAffine ![1,-1,0,1] '' atlasSet 17 :=
  atlas_single_edge 36 49 (by decide) (by decide)

theorem atlas37_subset32 : atlasSet 37 ⊆ atlasSet 32 := by
  have he := finite_atlas_points_exact 27
  change atlasSet 37={thirdPoint (atlasEndNum 32 1)} at he
  rw [he]
  rintro x rfl
  exact atlasEnd_mem 32 1

theorem atlas38_unary : atlasSet 38=branchAffine ![1,-1,0,1] '' atlasSet 32 := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,y,hy,hxy⟩ := (atlasSet_step _ _).mp hx
    have hh : e=51 ∨ e=52 := (by decide : ∀ e : Fin 58,atlasSource e=38 → e=51 ∨ e=52) e he
    rcases hh with rfl|rfl
    · exact ⟨y,hy,hxy⟩
    · exact ⟨y,atlas37_subset32 hy,hxy⟩
  · rintro ⟨y,hy,hxy⟩
    exact (atlasSet_step _ _).mpr ⟨51,by decide,y,hy,hxy⟩

def arc41 : ReversingZipper.Interval ≃ₜ atlasSet 41 := arcTransfer arc13 atlas41_unary

def arc35 : ReversingZipper.Interval ≃ₜ atlasSet 35 := arcTransfer arc41 atlas35_unary

def arc32 : ReversingZipper.Interval ≃ₜ atlasSet 32 := arcTransfer arc35 atlas32_unary

def arc8 : ReversingZipper.Interval ≃ₜ atlasSet 8 := arcTransfer arc32 atlas8_unary

def arc36 : ReversingZipper.Interval ≃ₜ atlasSet 36 := arcTransfer arc17 atlas36_unary

def arc38 : ReversingZipper.Interval ≃ₜ atlasSet 38 := arcTransfer arc32 atlas38_unary

def arcState : Fin 12 → Fin 44 := ![2,8,9,13,17,20,26,32,35,36,38,41]

def atlasArcHomeomorph : (s : Fin 12) → ReversingZipper.Interval ≃ₜ atlasSet (arcState s) :=
  (Fin.cases principalArcHomeomorph (Fin.cases arc8 (Fin.cases arc9 (Fin.cases arc13 (Fin.cases arc17 (Fin.cases arc20 (Fin.cases arc26 (Fin.cases arc32 (Fin.cases arc35 (Fin.cases arc36 (Fin.cases arc38 (Fin.cases arc41 (fun i => Fin.elim0 i)))))))))))))

theorem all_atlas_arcs (s : Fin 12) : Nonempty (ReversingZipper.Interval ≃ₜ atlasSet (arcState s)) :=
  ⟨atlasArcHomeomorph s⟩

end RauzyN4
