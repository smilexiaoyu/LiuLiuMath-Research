import RauzyN4.JointWitness

/-! Exact periodic common-point stars of the complete equal-scale lattice tiles.
A star cardinality is not an assertion about the topology of the intersection. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem bitInt_injective : Function.Injective bitInt := by
  intro a c h
  funext i
  have he := congrFun h i
  cases ha : a i <;> cases hc : c i <;> simp [bitInt,ha,hc] at he ⊢

def periodicStar (a : Fin 4 → Bool) : Finset Z4 :=
  (sameWeightMasks a).image (fun c => bitInt a-bitInt c)

theorem periodicStar_zero (a : Fin 4 → Bool) : (0 : Z4) ∈ periodicStar a := by
  apply Finset.mem_image.mpr
  exact ⟨a,by simp [sameWeightMasks],sub_self _⟩

theorem periodicStar_a3 (a : Fin 4 → Bool) : ∀ q ∈ periodicStar a,IsA3 q := by
  intro q hq
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hq
  have he : maskSum c=maskSum a := (Finset.mem_filter.mp hc).2
  dsimp [IsA3]
  try simp only [Pi.sub_apply]
  unfold maskSum at he
  linarith

theorem periodicStar_compatible (a : Fin 4 → Bool) : Compatible (periodicStar a) := by
  intro q hq r hr i
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hr
  have hb := bitInt_bounds c i
  have hd := bitInt_bounds d i
  try simp only [Pi.sub_apply]
  omega

theorem periodicStar_common_point (a : Fin 4 → Bool) (ha : ∃ i,a i=false) :
    periodicPoint a ∈ jointSet (periodicStar a) := by
  intro q hq
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hq
  have he : maskSum c=maskSum a := (Finset.mem_filter.mp hc).2
  have hzc : ∃ i,c i=false := maskSum_zero_equivalence a c he.symm ha
  have hd := periodicPoint_difference a c (by rw [total_bitVector,total_bitVector,he])
  have hv : latticeVec (bitInt a-bitInt c)=bitVector a-bitVector c := by
    rw [← latticeVec_bitInt,← latticeVec_bitInt]
    ext i
    simp [latticeVec]
  change periodicPoint a-latticeVec (bitInt a-bitInt c) ∈ originalTile
  rw [hv,← hd]
  simpa using periodicPoint_mem_tile c hzc

theorem periodicStar_card (a : Fin 4 → Bool) :
    (periodicStar a).card=(sameWeightMasks a).card := by
  apply Finset.card_image_iff.mpr
  intro c _ d _ h
  exact bitInt_injective (sub_right_injective h)

/-- The binomial-layer counts are kernel-normalized finite arithmetic. -/
theorem periodicStar_card_layers : ∀ a : Fin 4 → Bool,
    (sameWeightMasks a).card=if maskSum a=2 then 6 else if maskSum a=1 ∨ maskSum a=3 then 4 else 1 := by decide

def nontrivialPeriods : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun a => (∃ i,a i=true) ∧ ∃ i,a i=false)

theorem nontrivialPeriods_card : nontrivialPeriods.card=14 := by decide

def fourteenStars : Finset (Finset Z4) := nontrivialPeriods.image periodicStar

theorem fourteenStars_card : fourteenStars.card=14 := by decide

theorem fourteenStars_layer_counts :
    (fourteenStars.filter (fun U => U.card=4)).card=8 ∧
    (fourteenStars.filter (fun U => U.card=6)).card=6 := by decide

theorem compatible_subset_star {U : Finset Z4} (h0 : (0 : Z4) ∈ U) (hU : Compatible U)
    (ha : ∀ q ∈ U,IsA3 q) : U ⊆ periodicStar (topMask U) := by
  intro q hq
  apply Finset.mem_image.mpr
  refine ⟨residualMask (topMask U) q,?_,?_⟩
  · simp only [sameWeightMasks,Finset.mem_filter,Finset.mem_univ,true_and]
    exact residual_maskSum (residualMask_sub h0 hU hq) (ha q hq)
  · rw [residualMask_sub h0 hU hq]
    abel

theorem normalized_family_has_star {U : Finset Z4} (h0 : (0 : Z4) ∈ U)
    (ha : ∀ q ∈ U,IsA3 q) (hn : (jointSet U).Nonempty) (hbig : U.Nontrivial) :
    ∃ a ∈ nontrivialPeriods,U ⊆ periodicStar a ∧ periodicPoint a ∈ jointSet U := by
  have hc := joint_implies_compatible hn
  have hp : ∃ i,topMask U i=true := by
    by_contra hnot
    have hall : ∀ i,topMask U i=false := by
      intro i
      cases h : topMask U i with
      | false => rfl
      | true => exact (hnot ⟨i,h⟩).elim
    have hzero : ∀ q ∈ U,q=0 := by
      intro q hq
      have hqle (i : Fin 4) : q i ≤ 0 := by
        have h := topMask_bounds h0 hc hq i
        simp only [bitInt,hall,Bool.false_eq_true,ite_false,zero_sub] at h
        omega
      have hz : q 0+q 1+q 2+q 3=0 := ha q hq
      have h1 := hqle 0
      have h2 := hqle 1
      have h3 := hqle 2
      have h4 := hqle 3
      apply (vec4_ext_iff q 0).mpr
      simp only [Pi.zero_apply]
      omega
    obtain ⟨q,hq,r,hr,hqr⟩ := hbig
    exact hqr ((hzero q hq).trans (hzero r hr).symm)
  refine ⟨topMask U,?_,compatible_subset_star h0 hc ha,compatible_periodic_witness h0 hc ha⟩
  simp only [nontrivialPeriods,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨hp,topMask_has_zero h0 hc ha⟩

def normalizeFamily (U : Finset Z4) (r : Z4) : Finset Z4 := U.image (fun q => q-r)

theorem normalizeFamily_card (U : Finset Z4) (r : Z4) : (normalizeFamily U r).card=U.card := by
  apply Finset.card_image_iff.mpr
  intro q _ s _ h
  exact sub_left_injective h

theorem normalizeFamily_zero {U : Finset Z4} {r : Z4} (hr : r ∈ U) :
    (0 : Z4) ∈ normalizeFamily U r := Finset.mem_image.mpr ⟨r,hr,sub_self r⟩

theorem normalizeFamily_a3 {U : Finset Z4} (hU : ∀ q ∈ U,IsA3 q) {r : Z4} (hr : r ∈ U) :
    ∀ q ∈ normalizeFamily U r,IsA3 q := by
  intro q hq
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
  have h1 : s 0+s 1+s 2+s 3=0 := hU s hs
  have h2 : r 0+r 1+r 2+r 3=0 := hU r hr
  dsimp [IsA3]
  try simp only [Pi.sub_apply]
  omega

theorem normalizeFamily_compatible {U : Finset Z4} (hU : Compatible U) (r : Z4) :
    Compatible (normalizeFamily U r) := by
  intro q hq s hs i
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
  have h := hU a ha b hb i
  try simp only [Pi.sub_apply]
  omega

/-- Global multiplicity bound, without assuming that the family contains 0. -/
theorem all_lattice_joint_card {U : Finset Z4} (ha : ∀ q ∈ U,IsA3 q)
    (hn : (jointSet U).Nonempty) : U.card ≤ 6 := by
  rcases U.eq_empty_or_nonempty with he|hne
  · simp [he]
  · obtain ⟨r,hr⟩ := hne
    have h := compatible_family_card (normalizeFamily_zero hr)
      (normalizeFamily_compatible (joint_implies_compatible hn) r) (normalizeFamily_a3 ha hr)
    rwa [normalizeFamily_card] at h

def sixfoldStar : Finset Z4 := periodicStar ![true,true,false,false]

theorem sixfoldStar_certified : sixfoldStar.card=6 ∧
    (∀ q ∈ sixfoldStar,IsA3 q) ∧ (jointSet sixfoldStar).Nonempty := by
  refine ⟨?_,periodicStar_a3 _,?_⟩
  · decide
  · exact ⟨periodicPoint ![true,true,false,false],periodicStar_common_point _ (by decide)⟩

end RauzyN4
