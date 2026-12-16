import RauzyN4.Neighbors

/-! Common-point semantics for full, equal-scale ORIGINAL A3 lattice translates.
These theorems do NOT apply to coloured subtiles or mixed-scale descendants. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def bitInt (a : Fin 4 → Bool) : Z4 := fun i => if a i then 1 else 0

def maskSum (a : Fin 4 → Bool) : ℤ := bitInt a 0+bitInt a 1+bitInt a 2+bitInt a 3

theorem bitInt_bounds (a : Fin 4 → Bool) (i : Fin 4) : 0 ≤ bitInt a i ∧ bitInt a i ≤ 1 := by
  cases h : a i <;> simp [bitInt,h]

theorem latticeVec_bitInt (a : Fin 4 → Bool) : latticeVec (bitInt a)=bitVector a := by
  funext i
  cases h : a i <;> simp [latticeVec,bitInt,bitVector,h]

theorem total_bitVector (a : Fin 4 → Bool) : total (bitVector a)=(maskSum a : ℝ) := by
  rw [← latticeVec_bitInt]
  simp [total,latticeVec,maskSum]

def Compatible (U : Finset Z4) : Prop :=
  ∀ q ∈ U, ∀ r ∈ U, ∀ i : Fin 4, -1 ≤ q i-r i ∧ q i-r i ≤ 1

def jointSet (U : Finset Z4) : Set R4 := {x | ∀ q ∈ U,x ∈ translatedTile q}

def topMask (U : Finset Z4) (i : Fin 4) : Bool := decide (∃ q ∈ U,q i=1)

def residualMask (a : Fin 4 → Bool) (q : Z4) (i : Fin 4) : Bool := decide (bitInt a i-q i=1)

theorem compatible_bounds {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U)
    {q : Z4} (hq : q ∈ U) (i : Fin 4) : -1 ≤ q i ∧ q i ≤ 1 := by
  simpa only [Pi.zero_apply,sub_zero] using hU q hq 0 h0 i

theorem topMask_bounds {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U)
    {q : Z4} (hq : q ∈ U) (i : Fin 4) :
    bitInt (topMask U) i-q i=0 ∨ bitInt (topMask U) i-q i=1 := by
  have hb := compatible_bounds h0 hU hq i
  by_cases ht : ∃ r ∈ U,r i=1
  · obtain ⟨r,hr,hri⟩ := ht
    have hd := hU q hq r hr i
    have hm : topMask U i=true := by simp only [topMask,decide_eq_true_eq]; exact ⟨r,hr,hri⟩
    simp only [bitInt,hm,ite_true]
    omega
  · have hqi : q i ≠ 1 := fun he => ht ⟨q,hq,he⟩
    have hm : topMask U i=false := by simp only [topMask,decide_eq_false_iff_not]; exact ht
    simp only [bitInt,hm,Bool.false_eq_true,ite_false,zero_sub]
    omega

theorem residualMask_sub {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U)
    {q : Z4} (hq : q ∈ U) : bitInt (residualMask (topMask U) q)=bitInt (topMask U)-q := by
  funext i
  have hb := topMask_bounds h0 hU hq i
  change (if decide (bitInt (topMask U) i-q i=1) then (1 : ℤ) else 0)=bitInt (topMask U) i-q i
  rcases hb with hb|hb <;> simp [hb]

theorem residual_maskSum {a : Fin 4 → Bool} {q : Z4}
    (hsub : bitInt (residualMask a q)=bitInt a-q) (hq : IsA3 q) :
    maskSum (residualMask a q)=maskSum a := by
  simp only [maskSum,hsub,Pi.sub_apply]
  change q 0+q 1+q 2+q 3=0 at hq
  linarith

theorem topMask_has_zero {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U)
    (ha : ∀ q ∈ U,IsA3 q) : ∃ i,topMask U i=false := by
  by_contra hn
  have hall : ∀ i,topMask U i=true := by
    intro i
    cases h : topMask U i with
    | false => exact (hn ⟨i,h⟩).elim
    | true => rfl
  have he0 : ∃ q ∈ U,q 0=1 := by simpa only [topMask,decide_eq_true_eq] using hall 0
  obtain ⟨q,hq,hq0⟩ := he0
  have hb (i : Fin 4) : 0 ≤ q i := by
    have hh := topMask_bounds h0 hU hq i
    simp only [bitInt,hall,ite_true] at hh
    omega
  have hz : q 0+q 1+q 2+q 3=0 := ha q hq
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  omega

theorem maskSum_zero_equivalence : ∀ a c : Fin 4 → Bool,
    maskSum a=maskSum c → (∃ i,a i=false) → ∃ i,c i=false := by decide

theorem residualMask_has_zero {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U)
    (ha : ∀ q ∈ U,IsA3 q) {q : Z4} (hq : q ∈ U) :
    ∃ i,residualMask (topMask U) q i=false :=
  maskSum_zero_equivalence _ _ (residual_maskSum (residualMask_sub h0 hU hq) (ha q hq)).symm
    (topMask_has_zero h0 hU ha)

theorem compatible_periodic_witness {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U)
    (ha : ∀ q ∈ U,IsA3 q) : periodicPoint (topMask U) ∈ jointSet U := by
  intro q hq
  have hsub := residualMask_sub h0 hU hq
  have hsum := residual_maskSum hsub (ha q hq)
  have hd := periodicPoint_difference (topMask U) (residualMask (topMask U) q)
    (by rw [total_bitVector,total_bitVector,hsum])
  have he : bitVector (topMask U)-bitVector (residualMask (topMask U) q)=latticeVec q := by
    rw [← latticeVec_bitInt,← latticeVec_bitInt,hsub]
    ext i
    simp [latticeVec]
  rw [he] at hd
  change periodicPoint (topMask U)-latticeVec q ∈ originalTile
  rw [← hd]
  simpa using periodicPoint_mem_tile (residualMask (topMask U) q)
    (residualMask_has_zero h0 hU ha hq)

theorem joint_implies_compatible {U : Finset Z4} (hn : (jointSet U).Nonempty) : Compatible U := by
  obtain ⟨x,hx⟩ := hn
  intro q hq r hr i
  have hqK : x-latticeVec q ∈ originalTile := hx q hq
  have hrK : x-latticeVec r ∈ originalTile := hx r hr
  have hh := originalTile_coordinate_oscillation hrK hqK i
  have he : (x-latticeVec r) i-(x-latticeVec q) i=((q i-r i : ℤ) : ℝ) := by
    simp [latticeVec]
  rw [he] at hh
  have hL : (-2 : ℤ)<q i-r i := by exact_mod_cast (abs_lt.mp hh).1
  have hR : q i-r i<(2 : ℤ) := by exact_mod_cast (abs_lt.mp hh).2
  omega

/-- Exact finite joint nonemptiness, NOT merely independent pair witnesses.
Every positive answer has one displayed full four-periodic common point. -/
theorem joint_nonempty_iff_compatible {U : Finset Z4} (h0 : (0 : Z4) ∈ U)
    (ha : ∀ q ∈ U,IsA3 q) : (jointSet U).Nonempty ↔ Compatible U := by
  constructor
  · exact joint_implies_compatible
  · intro hc
    exact ⟨periodicPoint (topMask U),compatible_periodic_witness h0 hc ha⟩

def sameWeightMasks (a : Fin 4 → Bool) : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun c => maskSum c=maskSum a)

theorem sameWeightMasks_card : ∀ a : Fin 4 → Bool,(sameWeightMasks a).card ≤ 6 := by decide

theorem residualMask_injOn {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U) :
    Set.InjOn (residualMask (topMask U)) (↑U : Set Z4) := by
  intro q hq r hr he
  have hqsub := residualMask_sub h0 hU hq
  have hrsub := residualMask_sub h0 hU hr
  have hh := congrArg bitInt he
  rw [hqsub,hrsub] at hh
  exact sub_right_injective hh

theorem compatible_family_card {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U)
    (ha : ∀ q ∈ U,IsA3 q) : U.card ≤ 6 := by
  have hsub : U.image (residualMask (topMask U)) ⊆ sameWeightMasks (topMask U) := by
    intro a hh
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hh
    simp only [sameWeightMasks,Finset.mem_filter,Finset.mem_univ,true_and]
    exact residual_maskSum (residualMask_sub h0 hU hq) (ha q hq)
  calc
    U.card=(U.image (residualMask (topMask U))).card :=
      (Finset.card_image_iff.mpr (residualMask_injOn h0 hU)).symm
    _ ≤ (sameWeightMasks (topMask U)).card := Finset.card_le_card hsub
    _ ≤ 6 := sameWeightMasks_card _

/-- At most six distinct equal-scale original lattice tiles meet at any point. -/
theorem joint_family_card {U : Finset Z4} (h0 : (0 : Z4) ∈ U)
    (ha : ∀ q ∈ U,IsA3 q) (hn : (jointSet U).Nonempty) : U.card ≤ 6 :=
  compatible_family_card h0 (joint_implies_compatible hn) ha

end RauzyN4
