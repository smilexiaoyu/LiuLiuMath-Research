import RauzyN4.RootNerve

/-! Uniqueness of every maximal periodic common-point star. The first digit
of EVERY participating full address is forced, and the argument iterates. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev Mask := Fin 4 → Bool

def MaskFamily (k : ℤ) (D : Mask → Digits) : Prop :=
  ∀ c c' : Mask,maskSum c=k → maskSum c'=k →
    originalCode (D c)-originalCode (D c')=P (latticeVec (bitInt c-bitInt c'))

theorem proper_mask_of_weight : ∀ c : Mask,1 ≤ maskSum c → maskSum c ≤ 3 → c ∈ nontrivialPeriods := by decide

theorem proper_mask_weight : ∀ c : Mask,c ∈ nontrivialPeriods → 1 ≤ maskSum c ∧ maskSum c ≤ 3 := by decide

theorem mask_difference_neighbor : ∀ c c' : Mask,maskSum c=maskSum c' → c ≠ c' →
    bitInt c-bitInt c' ∈ eighteenShifts := by decide

theorem mask_head_test : ∀ c : Mask,c ∈ nontrivialPeriods → ∀ e : Bool,
    (∀ c' : Mask,maskSum c'=maskSum c → c' ≠ c →
      ∃ d : Bool,carryNext (bitInt c-bitInt c') d e ∈ twentyEightCarries) → e=c 0 := by decide

theorem MaskFamily.head_digit {k : ℤ} {D : Mask → Digits} (hk : 1 ≤ k ∧ k ≤ 3)
    (hF : MaskFamily k D) {c : Mask} (hc : maskSum c=k) : D c 0=c 0 := by
  apply mask_head_test c (proper_mask_of_weight c (by omega) (by omega))
  intro c' hc' hne
  have hN := mask_difference_neighbor c c' hc'.symm hne.symm
  have hC := hF c c' hc (hc'.trans hc)
  exact ⟨D c' 0,actual_carry_mem hN hC 1⟩

def rotateMask (c : Mask) : Mask := ![c 1,c 2,c 3,c 0]
def unrotateMask (c : Mask) : Mask := ![c 3,c 0,c 1,c 2]

theorem rotateMask_weight : ∀ c : Mask,maskSum (rotateMask c)=maskSum c := by decide

theorem unrotateMask_weight : ∀ c : Mask,maskSum (unrotateMask c)=maskSum c := by decide

theorem unrotate_rotateMask : ∀ c : Mask,unrotateMask (rotateMask c)=c := by decide

theorem rotate_unrotateMask : ∀ c : Mask,rotateMask (unrotateMask c)=c := by decide

theorem rotated_carry_identity : ∀ c c' : Mask,maskSum c=maskSum c' →
    carryNext (bitInt (unrotateMask c)-bitInt (unrotateMask c'))
      (unrotateMask c' 0) (unrotateMask c 0)=bitInt c-bitInt c' := by decide

def tailFamily (D : Mask → Digits) (c : Mask) : Digits := drop 1 (D (unrotateMask c))

theorem MaskFamily.tail {k : ℤ} {D : Mask → Digits} (hk : 1 ≤ k ∧ k ≤ 3)
    (hF : MaskFamily k D) : MaskFamily k (tailFamily D) := by
  intro c c' hc hc'
  have hw : maskSum (unrotateMask c)=k := (unrotateMask_weight c).trans hc
  have hw' : maskSum (unrotateMask c')=k := (unrotateMask_weight c').trans hc'
  have hf := hF (unrotateMask c) (unrotateMask c') hw hw'
  have ht := intCarry_projection_tail (D (unrotateMask c')) (D (unrotateMask c)) hf 1
  change P (latticeVec (carryNext (bitInt (unrotateMask c)-bitInt (unrotateMask c'))
      (D (unrotateMask c') 0) (D (unrotateMask c) 0)))=_ at ht
  rw [hF.head_digit hk hw',hF.head_digit hk hw,rotated_carry_identity c c' (hc.trans hc'.symm)] at ht
  exact ht.symm

theorem period4_rotate (c : Mask) (n : ℕ) : period4 (rotateMask c) n=period4 c (n+1) := by
  have hr : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hr with hr|hr|hr|hr <;> simp [period4,rotateMask,Nat.add_mod,hr]

theorem MaskFamily.digit_eq_period {k : ℤ} {D : Mask → Digits} (hk : 1 ≤ k ∧ k ≤ 3)
    (hF : MaskFamily k D) {c : Mask} (hc : maskSum c=k) (n : ℕ) : D c n=period4 c n := by
  induction n generalizing D c with
  | zero => exact hF.head_digit hk hc
  | succ n ih =>
    have h := ih (hF.tail hk) ((rotateMask_weight c).trans hc)
    change drop 1 (D (unrotateMask (rotateMask c))) n=period4 (rotateMask c) n at h
    rw [unrotate_rotateMask,period4_rotate] at h
    simpa only [drop,Nat.add_comm 1 n] using h

theorem MaskFamily.code_eq_periodicPoint {k : ℤ} {D : Mask → Digits} (hk : 1 ≤ k ∧ k ≤ 3)
    (hF : MaskFamily k D) {c : Mask} (hc : maskSum c=k) : originalCode (D c)=periodicPoint c := by
  have hd : D c=period4 c := funext (hF.digit_eq_period hk hc)
  rw [hd,code_period4]

theorem star_point_address_family {a : Mask} {x : R4} (hx : x ∈ jointSet (periodicStar a)) :
    ∃ D : Mask → Digits,MaskFamily (maskSum a) D ∧ originalCode (D a)=x := by
  have hd (c : Mask) : ∃ d : Digits,maskSum c=maskSum a →
      originalCode d=x-latticeVec (bitInt a-bitInt c) := by
    by_cases hc : maskSum c=maskSum a
    · have hq : bitInt a-bitInt c ∈ periodicStar a := by
        apply Finset.mem_image.mpr
        exact ⟨c,by simp [sameWeightMasks,hc],rfl⟩
      obtain ⟨d,_,he⟩ := hx _ hq
      exact ⟨d,fun _ => he⟩
    · exact ⟨fun _ => false,fun h => (hc h).elim⟩
  choose D hD using hd
  refine ⟨D,?_,?_⟩
  · intro c c' hc hc'
    have ha3 : IsA3 (bitInt c-bitInt c') := by
      change mass (bitInt c-bitInt c')=0
      rw [mass_sub]
      change maskSum c-maskSum c'=0
      omega
    rw [hD c hc,hD c' hc',P_eq_self (latticeVec_mem ha3)]
    simp only [latticeVec_sub]
    abel
  · simpa only [sub_self,latticeVec_zero,sub_zero] using hD a rfl

/-- Every one of the 14 complete maximal stars is exactly its displayed point.
This uses digit forcing at ALL depths, not a finite prefix comparison. -/
theorem periodic_star_eq_singleton {a : Mask} (ha : a ∈ nontrivialPeriods) :
    jointSet (periodicStar a)={periodicPoint a} := by
  ext x
  constructor
  · intro hx
    obtain ⟨D,hF,hDx⟩ := star_point_address_family hx
    have he := hF.code_eq_periodicPoint (proper_mask_weight a ha) rfl
    exact hDx.symm.trans he
  · rintro rfl
    exact periodicStar_common_point a (Finset.mem_filter.mp ha).2.2

end RauzyN4
