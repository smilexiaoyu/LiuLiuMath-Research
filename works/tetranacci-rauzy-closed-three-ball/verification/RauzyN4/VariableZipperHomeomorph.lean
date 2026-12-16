import RauzyN4.VariableZipperEndpoints

/-! Full injectivity of variable-arity curves, including all transient
single-child states and every seam parameter. Weighted parameter shrinkage
rules out hidden same-address intervals; no sampled prefix is used. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.VariableZipper
open ReversingZipper
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : Data S) (C : ChainData D)

include C in
theorem ChainData.cross_parameters (s : S) (i j : Fin 3)
    (hi : i.val ≤ (D.lastIndex s).val) (hj : j.val ≤ (D.lastIndex s).val) (hij : i.val<j.val)
    (t u : Interval)
    (h : branchAffine (D.label s i) (curve D (D.target s i) (signed (D.reverse s i) t))=
         branchAffine (D.label s j) (curve D (D.target s j) (signed (D.reverse s j) u))) :
    embed D s i hi t=embed D s j hj u := by
  have hm0 : branchAffine (D.label s i) (curve D (D.target s i) (signed (D.reverse s i) t)) ∈
      branchAffine (D.label s i) '' C.carrier (D.target s i) := ⟨_,C.toCarrierData.curve_mem D _ _,rfl⟩
  have hm1 : branchAffine (D.label s i) (curve D (D.target s i) (signed (D.reverse s i) t)) ∈
      branchAffine (D.label s j) '' C.carrier (D.target s j) := ⟨_,C.toCarrierData.curve_mem D _ _,h.symm⟩
  obtain ⟨hidx,he0,he1⟩ := C.cross s i j hi hj hij _ hm0 hm1
  have ht0 := branch_injective_plane (D.label s i) (curve_plane D _ _) (D.point_plane _ _) he0
  have hu0 := branch_injective_plane (D.label s j) (curve_plane D _ _) (D.point_plane _ _) (h.symm.trans he1)
  have ht1 := C.endpoint_fiber D ht0
  have hu1 := C.endpoint_fiber D hu0
  rw [← signed_end] at ht1 hu1
  have ht : t=endParam 1 := by
    have hh := congrArg (signed (D.reverse s i)) ht1
    simpa only [signed_involution] using hh
  have hu : u=endParam 0 := by
    have hh := congrArg (signed (D.reverse s j)) hu1
    simpa only [signed_involution] using hh
  rw [ht,hu]
  apply Subtype.ext
  change ((i:ℝ)+1)/denom D s=((j:ℝ)+0)/denom D s
  congr 1
  exact_mod_cast hidx

include C in
theorem ChainData.distinct_branches (s : S) (i j : Fin 3)
    (hi : i.val ≤ (D.lastIndex s).val) (hj : j.val ≤ (D.lastIndex s).val) (hij : i ≠ j)
    (t u : Interval)
    (h : branchAffine (D.label s i) (curve D (D.target s i) (signed (D.reverse s i) t))=
         branchAffine (D.label s j) (curve D (D.target s j) (signed (D.reverse s j) u))) :
    embed D s i hi t=embed D s j hj u := by
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact C.cross_parameters D s i j hi hj hlt t u h
  · exact (C.cross_parameters D s j i hj hi hlt u t h.symm).symm

theorem ChainData.fiber_bound (n : ℕ) (s : S) (t u : Interval)
    (h : curve D s t=curve D s u) : C.weight s*|(t:ℝ)-(u:ℝ)| ≤ 10*(9/10 : ℝ)^n := by
  induction n generalizing s t u with
  | zero =>
    have hh := mul_le_mul_of_nonneg_left (parameter_distance_le_one t u) (C.weight_pos s).le
    simp only [pow_zero,mul_one]
    linarith [C.weight_le s]
  | succ n ih =>
    obtain ⟨i,hi,a,rfl⟩ := interval_coverage D s t
    obtain ⟨j,hj,b,rfl⟩ := interval_coverage D s u
    rw [curve_embed,curve_embed] at h
    by_cases hij : i=j
    · subst j
      have hab := branch_injective_plane (D.label s i) (curve_plane D _ _) (curve_plane D _ _) h
      have hb := ih (D.target s i) (signed (D.reverse s i) a) (signed (D.reverse s i) b) hab
      have hh := C.weighted_step D s i hi a b
      rw [pow_succ]
      nlinarith
    · rw [C.distinct_branches D s i j hi hj hij a b h,sub_self,abs_zero,mul_zero]
      positivity

include C in
theorem ChainData.curve_injective (s : S) : Function.Injective (curve D s) := by
  intro t u h
  have hz : C.weight s*|(t:ℝ)-(u:ℝ)|=0 := by
    apply le_antisymm _ (mul_nonneg (C.weight_pos s).le (abs_nonneg _))
    by_contra hn
    have hp : 0<C.weight s*|(t:ℝ)-(u:ℝ)| := lt_of_not_ge hn
    have ht : Tendsto (fun n : ℕ => 10*(9/10 : ℝ)^n) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(9/10 : ℝ)|<1)
      simpa using hpow.const_mul 10
    obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds hp)).exists
    exact (not_lt.mpr (C.fiber_bound D n s t u h)) hn
  have hab : |(t:ℝ)-(u:ℝ)|=0 := (mul_eq_zero.mp hz).resolve_left (C.weight_pos s).ne'
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hab))

def ChainData.parameterization (s : S) : Interval → C.carrier s :=
  fun t => ⟨curve D s t,C.toCarrierData.curve_mem D s t⟩

theorem ChainData.parameterization_continuous (s : S) : Continuous (C.parameterization D s) :=
  (curve D s).continuous.subtype_mk _

theorem ChainData.parameterization_bijective (s : S) : Function.Bijective (C.parameterization D s) := by
  constructor
  · intro t u h
    exact C.curve_injective D s (congrArg Subtype.val h)
  · rintro ⟨x,hx⟩
    rw [← C.toCarrierData.curve_range D] at hx
    obtain ⟨t,ht⟩ := hx
    exact ⟨t,Subtype.ext ht⟩

/-- A concrete homeomorphism, with full range and inverse continuity. -/
def ChainData.homeomorph (s : S) : Interval ≃ₜ C.carrier s :=
  Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective (C.parameterization D s) (C.parameterization_bijective D s))
    (C.parameterization_continuous D s) (C.parameterization_continuous D s).isClosedMap

theorem ChainData.homeomorph_endpoint (s : S) (k : Fin 2) :
    (C.homeomorph D s (endParam k):R4)=D.point s k := curve_endpoint D s k

end RauzyN4.VariableZipper
