import RauzyN4.FiniteWords
import RauzyN4.Inverse

/-! Original A3 lattice coverage, without assuming a ball or a tiling theorem. -/
noncomputable section
open Set Pointwise Filter Topology
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 2000000

def latticeSet : Set R4 := latticeVec '' {q : Z4 | IsA3 q}
def coveredSet : Set R4 := originalTile+latticeSet

theorem stablePlane_isClosed : IsClosed stablePlane :=
  isClosed_eq (by unfold total; fun_prop) continuous_const

theorem latticeSet_eq : latticeSet=stablePlane ∩ {x : R4 | ∀ i,x i ∈ range (fun n : ℤ => (n : ℝ))} := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨latticeVec_mem hq,fun i => ⟨q i,rfl⟩⟩
  · rintro ⟨hx,hi⟩
    choose q hq using hi
    have he : latticeVec q=x := by ext i; exact hq i
    refine ⟨q,?_,he⟩
    have hm : (mass q : ℝ)=0 := by rw [← total_latticeVec,he]; exact hx
    exact_mod_cast hm

theorem latticeSet_isClosed : IsClosed latticeSet := by
  rw [latticeSet_eq]
  apply stablePlane_isClosed.inter
  have hh (i : Fin 4) : IsClosed {x : R4 | x i ∈ range (fun n : ℤ => (n : ℝ))} :=
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i)
  convert isClosed_iInter hh using 1
  ext x
  simp

theorem coveredSet_isClosed : IsClosed coveredSet :=
  latticeSet_isClosed.add_left_of_isCompact originalTile_isCompact

theorem mem_coveredSet_iff (x : R4) :
    x ∈ coveredSet ↔ ∃ q : Z4,IsA3 q ∧ x ∈ translatedTile q := by
  constructor
  · rintro ⟨z,hz,l,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,by simpa [translatedTile] using hz⟩
  · rintro ⟨q,hq,hx⟩
    exact ⟨x-latticeVec q,hx,latticeVec q,⟨q,hq,rfl⟩,sub_add_cancel x _⟩

theorem coveredSet_subset_plane : coveredSet ⊆ stablePlane := by
  rintro x ⟨z,hz,l,⟨q,hq,rfl⟩,rfl⟩
  change total (z+latticeVec q)=0
  rw [total_add,originalTile_subset_plane hz,latticeVec_mem hq,add_zero]

theorem projection_nonnegative_covered (q : Z4) (hq : 0 ≤ mass q) : P (latticeVec q) ∈ coveredSet := by
  obtain ⟨c,hc,hk⟩ := every_nonnegative_mass (mass q).toNat
  have hm : mass c=mass q := hc.trans (Int.toNat_of_nonneg hq)
  have ha : IsA3 (q-c) := by change mass (q-c)=0; rw [mass_sub,hm,sub_self]
  refine ⟨P (latticeVec c),hk,latticeVec (q-c),⟨q-c,ha,rfl⟩,?_⟩
  have hp : P (latticeVec (q-c))=latticeVec (q-c) := P_eq_self (latticeVec_mem ha)
  rw [← hp,latticeVec_sub,P_sub]
  abel

theorem projected_counts_tendsto : Tendsto (fun n => P (latticeVec (counts n))) atTop (𝓝 (0 : R4)) := by
  have hp : Tendsto (fun n : ℕ => 5*(9/10 : ℝ)^n) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(9/10 : ℝ)|<1)
    simpa using h.const_mul 5
  have ht := squeeze_zero_norm iterate_v_geometric hp
  simpa only [iterate_v_counts,countR] using ht

theorem projection_integer_covered (q : Z4) : P (latticeVec q) ∈ coveredSet := by
  have ht : Tendsto (fun n => P (latticeVec (q+counts n))) atTop (𝓝 (P (latticeVec q))) := by
    simp only [latticeVec_add,P_add]
    simpa only [add_zero] using tendsto_const_nhds.add projected_counts_tendsto
  apply coveredSet_isClosed.mem_of_tendsto ht
  obtain ⟨N,hN⟩ := exists_nat_gt (-mass q)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply projection_nonnegative_covered
  rw [mass_add,mass_counts]
  have hn' : (N : ℤ)≤n := by exact_mod_cast hn
  have hw : (n : ℤ)+1≤(weight n : ℤ) := by exact_mod_cast weight_ge n
  omega

theorem P_norm_bound (x : R4) : ‖P x‖ ≤ 5*‖x‖ := by
  have ht : |total x| ≤ 4*‖x‖ := by
    have he : total x=∑ i : Fin 4,x i := by simp [total,Fin.sum_univ_succ]; ring
    rw [he]
    calc
      _ ≤ ∑ i : Fin 4,|x i| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ x
      _ ≤ ∑ i : Fin 4,‖x‖ := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
      _ = _ := by simp
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |x i-total x*perron i| ≤ _
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hv : |perron i|≤1 := by
    fin_cases i <;> norm_num [perron,abs_of_pos b_pos,abs_pow] <;>
      linarith only [b_upper,b_power2_upper,b_power3_upper,b_power4_upper]
  have hh := abs_sub (x i) (total x*perron i)
  rw [abs_mul] at hh
  have hm := mul_le_mul ht hv (abs_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  nlinarith

theorem H_block_norm (n : ℕ) {x : R4} (hx : x ∈ stablePlane) :
    ‖(H^[16*n]) x‖ ≤ (1/9 : ℝ)^n*‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : 16*(n+1)=16+16*n := by omega
    rw [he,Function.iterate_add_apply]
    calc
      _ ≤ (1/9 : ℝ)*‖(H^[16*n]) x‖ := H_sixteen_norm (iterate_mem_plane hx _)
      _ ≤ (1/9 : ℝ)*((1/9 : ℝ)^n*‖x‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem G_iterate_mem {x : R4} (hx : x ∈ stablePlane) (n : ℕ) : (G^[n]) x ∈ stablePlane := by
  cases n with
  | zero => exact hx
  | succ n => rw [Function.iterate_succ_apply']; exact G_mem_plane _

theorem H_G_iterate (n : ℕ) {x : R4} (hx : x ∈ stablePlane) : (H^[n]) ((G^[n]) x)=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' G,Function.iterate_succ_apply H,H_G,
      P_eq_self (G_iterate_mem hx n),ih]

def integerM (q : Z4) : Z4 := ![mass q,q 0,q 1,q 2]

theorem latticeVec_integerM (q : Z4) : latticeVec (integerM q)=M (latticeVec q) := by
  ext i
  fin_cases i <;> simp [integerM,latticeVec,M,total,mass]

theorem latticeVec_integerM_iterate (q : Z4) (n : ℕ) :
    latticeVec ((integerM^[n]) q)=(M^[n]) (latticeVec q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',latticeVec_integerM,ih]

def roundVector (x : R4) : Z4 := fun i => ⌊x i⌋

theorem norm_round_error (x : R4) : ‖x-latticeVec (roundVector x)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |x i-(⌊x i⌋ : ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith [Int.floor_le (x i)],by linarith [Int.lt_floor_add_one (x i)]⟩

def approximateCount (x : R4) (n : ℕ) : Z4 := (integerM^[16*n]) (roundVector ((G^[16*n]) x))
def approximant (x : R4) (n : ℕ) : R4 := P (latticeVec (approximateCount x n))

theorem approximant_formula (x : R4) (n : ℕ) :
    approximant x n=(H^[16*n]) (P (latticeVec (roundVector ((G^[16*n]) x)))) := by
  rw [approximant,approximateCount,latticeVec_integerM_iterate,← H_iterate_P]

theorem approximant_error {x : R4} (hx : x ∈ stablePlane) (n : ℕ) :
    ‖x-approximant x n‖ ≤ 5*(1/9 : ℝ)^n := by
  let y := (G^[16*n]) x
  have hy : y ∈ stablePlane := G_iterate_mem hx _
  have he : x-approximant x n=(H^[16*n]) (P (y-latticeVec (roundVector y))) := by
    rw [approximant_formula,P_sub,iterate_sub,P_eq_self hy,H_G_iterate _ hx]
  rw [he]
  calc
    _ ≤ (1/9 : ℝ)^n*‖P (y-latticeVec (roundVector y))‖ := H_block_norm n (total_P _)
    _ ≤ (1/9 : ℝ)^n*(5*‖y-latticeVec (roundVector y)‖) :=
      mul_le_mul_of_nonneg_left (P_norm_bound _) (by positivity)
    _ ≤ (1/9 : ℝ)^n*(5*1) := by gcongr; exact norm_round_error y
    _ = _ := by ring

theorem approximants_tendsto {x : R4} (hx : x ∈ stablePlane) :
    Tendsto (approximant x) atTop (𝓝 x) := by
  have hp : Tendsto (fun n : ℕ => 5*(1/9 : ℝ)^n) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
    simpa using h.const_mul 5
  have hh : Tendsto (fun n => x-approximant x n) atTop (𝓝 (0 : R4)) :=
    squeeze_zero_norm (approximant_error hx) hp
  simpa only [sub_sub_cancel,sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub hh

theorem coveredSet_eq_plane : coveredSet=stablePlane := by
  apply Set.Subset.antisymm coveredSet_subset_plane
  intro x hx
  apply coveredSet_isClosed.mem_of_tendsto (approximants_tendsto hx)
  exact Filter.Eventually.of_forall (fun n => projection_integer_covered (approximateCount x n))

/-- Every point of the original stable plane lies in an actual A3 translate. -/
theorem original_lattice_cover (x : R4) (hx : x ∈ stablePlane) :
    ∃ q : Z4,IsA3 q ∧ x ∈ translatedTile q := by
  apply (mem_coveredSet_iff x).mp
  rwa [coveredSet_eq_plane]

end RauzyN4
