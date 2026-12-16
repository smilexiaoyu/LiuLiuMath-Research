import RauzyN4.InteriorChain
import RauzyN4.StableChart

/-! Path connectedness of the genuine open interior. Closed contacts are
never used as if they were open passages: the four-cell bridge is certified
wholly inside the original relative interior. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

def planeVectorTranslation (u : stablePlane) : stablePlane ≃ₜ stablePlane where
  toFun x := ⟨(u : R4)+(x : R4),by change total ((u:R4)+(x:R4))=0; rw [total_add,u.property,x.property,add_zero]⟩
  invFun x := ⟨(x : R4)-(u : R4),by change total ((x:R4)-(u:R4))=0; rw [total_sub,x.property,u.property,sub_self]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

def planeDigitOffset (a : Bool) : stablePlane :=
  ⟨(if a then (1:ℝ) else 0) • v,by
    change total ((if a then (1:ℝ) else 0) • v)=0
    rw [total_smul]
    have hv : total v=0 := v_mem_plane
    rw [hv,mul_zero]⟩

def planeDigitHomeomorph (a : Bool) : stablePlane ≃ₜ stablePlane :=
  stableAction.trans (planeVectorTranslation (planeDigitOffset a))

@[simp] theorem planeCode_zero : planeCode (fun _ => false)=planeZero := Subtype.ext code_zero

theorem planeDigit_code (a : Bool) (d : Digits) :
    planeDigitHomeomorph a (planeCode d)=planeCode (cons a d) := by
  apply Subtype.ext
  exact (code_cons a d).symm

@[simp] theorem planeDigit_false_zero : planeDigitHomeomorph false planeZero=planeZero := by
  apply Subtype.ext
  change (0:ℝ) • v+H 0=0
  simp

@[simp] theorem planeDigit_true_zero : planeDigitHomeomorph true planeZero=planeV := by
  apply Subtype.ext
  change (1:ℝ) • v+H 0=v
  simp

theorem planeDigit_image_tile (a : Bool) :
    planeDigitHomeomorph a '' planeTranslate 0 ⊆ planeTranslate 0 := by
  rintro x ⟨y,hy,rfl⟩
  have hyK : (y : R4) ∈ originalTile := by
    simpa only [planeTranslate,translatedTile_zero,Set.mem_ofPred_eq] using hy
  change ((if a then (1:ℝ) else 0) • v+H (y : R4)) ∈ translatedTile 0
  rw [translatedTile_zero]
  exact binary_step_mem a hyK

theorem planeDigit_interior (a : Bool) {x : stablePlane} (hx : x ∈ interior (planeTranslate 0)) :
    planeDigitHomeomorph a x ∈ interior (planeTranslate 0) := by
  apply interior_mono (planeDigit_image_tile a)
  rw [← (planeDigitHomeomorph a).image_interior]
  exact ⟨x,hx,rfl⟩

theorem finiteCode_joined_zero (n : ℕ) (d : Digits) (hd : TailZero n d) :
    JoinedIn (interior (planeTranslate 0)) planeZero (planeCode d) := by
  induction n generalizing d with
  | zero =>
    have he : d=(fun _ => false) := funext (fun k => hd k (Nat.zero_le k))
    rw [he,planeCode_zero]
    exact JoinedIn.refl zero_interior
  | succ n ih =>
    have htail : TailZero n (drop 1 d) := by
      intro k hk
      exact hd (1+k) (by omega)
    have he : d=cons (d 0) (drop 1 d) := by
      funext k
      cases k with
      | zero => rfl
      | succ k => simp [drop,cons,Nat.add_comm]
    have hp := (ih (drop 1 d) htail).map (planeDigitHomeomorph (d 0)).continuous
    have hp' : JoinedIn (interior (planeTranslate 0)) (planeDigitHomeomorph (d 0) planeZero)
        (planeDigitHomeomorph (d 0) (planeCode (drop 1 d))) := by
      apply hp.mono
      rintro x ⟨y,hy,rfl⟩
      exact planeDigit_interior (d 0) hy
    rw [planeDigit_code,← he] at hp'
    cases h0 : d 0
    · simpa only [h0,planeDigit_false_zero] using hp'
    · rw [h0,planeDigit_true_zero] at hp'
      exact original_interior_zero_joined_v.trans hp'

theorem original_interior_zero_joined {x : stablePlane} (hx : x ∈ interior (planeTranslate 0)) :
    JoinedIn (interior (planeTranslate 0)) planeZero x := by
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨V,⟨hV,hP⟩,hVU⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp (isOpen_interior.mem_nhds hx)
  have hxK : (x : R4) ∈ originalTile := by
    have h0 : x ∈ planeTranslate 0 := interior_subset hx
    simpa only [planeTranslate,translatedTile_zero,Set.mem_ofPred_eq] using h0
  obtain ⟨d,_,hd⟩ := hxK
  have hxD : planeCode d=x := Subtype.ext hd
  have ht := truncated_planeCodes_tendsto d
  rw [hxD] at ht
  obtain ⟨n,hn⟩ := (ht.eventually hV).exists
  have hp := finiteCode_joined_zero n (truncate n d) (truncate_tail n d)
  exact hp.trans ((hP.joinedIn _ hn x (mem_of_mem_nhds hV)).mono hVU)

/-- The whole original relative interior, not just a finite open-block union. -/
theorem original_interior_isPathConnected : IsPathConnected (interior (planeTranslate 0)) :=
  ⟨planeZero,zero_interior,fun _ hx => original_interior_zero_joined hx⟩

end RauzyN4
