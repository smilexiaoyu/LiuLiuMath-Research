import RauzyN4.VariableZipperRange

/-! Endpoint rigidity for variable-arity original affine arc systems.
A weighted parameter contraction covers single-child transient states. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.VariableZipper
open ReversingZipper
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : Data S)

def slotEnd (b : Bool) (k : Fin 2) : Fin 2 := if b then 1-k else k

theorem signed_end (b : Bool) (k : Fin 2) : signed b (endParam k)=endParam (slotEnd b k) := by
  cases b <;> fin_cases k <;> simp [signed,slotEnd,endParam]

theorem slotEnd_ne (b : Bool) : slotEnd b 0 ≠ slotEnd b 1 := by cases b <;> decide

def endBranch (s : S) (k : Fin 2) : Fin 3 := if k=0 then 0 else D.lastIndex s

structure ChainData (D : Data S) extends CarrierData D where
  distinct : ∀ s,D.point s 0 ≠ D.point s 1
  cross : ∀ s (i j : Fin 3),i.val ≤ (D.lastIndex s).val → j.val ≤ (D.lastIndex s).val →
    i.val<j.val → ∀ x,
    x ∈ branchAffine (D.label s i) '' carrier (D.target s i) →
    x ∈ branchAffine (D.label s j) '' carrier (D.target s j) →
    i.val+1=j.val ∧
      x=branchAffine (D.label s i) (D.point (D.target s i) (slotEnd (D.reverse s i) 1)) ∧
      x=branchAffine (D.label s j) (D.point (D.target s j) (slotEnd (D.reverse s j) 0))
  weight : S → ℝ
  weight_pos : ∀ s,0<weight s
  weight_le : ∀ s,weight s ≤ 10
  parameter_contraction : ∀ s (j : Fin 3),j.val ≤ (D.lastIndex s).val →
    weight s ≤ (9/10 : ℝ)*denom D s*weight (D.target s j)

variable (C : ChainData D)

include C in
theorem ChainData.point_injective (s : S) : Function.Injective (D.point s) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (C.distinct s h).elim
  · exact (C.distinct s h.symm).elim
  · rfl

theorem endpoint_image (s : S) (k : Fin 2) :
    branchAffine (D.label s (endBranch D s k))
      (D.point (D.target s (endBranch D s k)) (slotEnd (D.reverse s (endBranch D s k)) k))=D.point s k := by
  fin_cases k
  · simpa [endBranch,slotEnd] using D.first s
  · simpa [endBranch,slotEnd] using D.last s

theorem ChainData.endpoint_branch_only (s : S) (k : Fin 2) (j : Fin 3)
    (hj : j.val ≤ (D.lastIndex s).val)
    (hx : D.point s k ∈ branchAffine (D.label s j) '' C.carrier (D.target s j)) :
    j=endBranch D s k := by
  fin_cases k
  · change j=0
    by_contra hn
    have hp : D.point s 0 ∈ branchAffine (D.label s 0) '' C.carrier (D.target s 0) :=
      ⟨_,C.toCarrierData.point_mem D _ _,endpoint_image D s 0⟩
    have hlt : (0:Fin 3).val<j.val := by have := j.isLt; have hn' := Fin.ext_iff.not.mp hn; simpa using Nat.pos_of_ne_zero hn'
    obtain ⟨_,he,_⟩ := C.cross s 0 j (Nat.zero_le _) hj hlt _ hp hx
    have hends := branch_injective_plane (D.label s 0) (D.point_plane _ _) (D.point_plane _ _)
      ((endpoint_image D s 0).trans he)
    exact slotEnd_ne _ (C.point_injective D _ hends)
  · change j=D.lastIndex s
    by_contra hn
    have hp : D.point s 1 ∈ branchAffine (D.label s (D.lastIndex s)) '' C.carrier (D.target s (D.lastIndex s)) :=
      ⟨_,C.toCarrierData.point_mem D _ _,endpoint_image D s 1⟩
    have hlt : j.val<(D.lastIndex s).val := lt_of_le_of_ne hj (by intro h; exact hn (Fin.ext h))
    obtain ⟨_,_,he⟩ := C.cross s j (D.lastIndex s) hj le_rfl hlt _ hx hp
    have hends := branch_injective_plane (D.label s (D.lastIndex s)) (D.point_plane _ _) (D.point_plane _ _)
      ((endpoint_image D s 1).trans he)
    exact slotEnd_ne _ (C.point_injective D _ hends).symm

theorem embed_same_distance (s : S) (j : Fin 3) (hj : j.val ≤ (D.lastIndex s).val) (t u : Interval) :
    |(embed D s j hj t:ℝ)-(embed D s j hj u:ℝ)|=|(t:ℝ)-(u:ℝ)|/denom D s := by
  change |((j:ℝ)+(t:ℝ))/denom D s-((j:ℝ)+(u:ℝ))/denom D s|=_
  have he : ((j:ℝ)+(t:ℝ))/denom D s-((j:ℝ)+(u:ℝ))/denom D s=((t:ℝ)-(u:ℝ))/denom D s := by ring
  rw [he,abs_div,abs_of_pos (denom_pos D s)]

theorem embed_endpoint (s : S) (k : Fin 2) (hj : (endBranch D s k).val ≤ (D.lastIndex s).val) :
    embed D s (endBranch D s k) hj (endParam k)=endParam k := by
  apply Subtype.ext
  fin_cases k
  · simp [embed,endBranch,endParam,leftEnd]
  · change (((D.lastIndex s).val:ℝ)+1)/denom D s=1
    exact div_self (denom_pos D s).ne'

theorem parameter_distance_le_one (t u : Interval) : |(t:ℝ)-(u:ℝ)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [t.property.1,t.property.2,u.property.1,u.property.2]

/-- One parameter step, with uniform decrease despite varying branch counts. -/
theorem ChainData.weighted_step (s : S) (j : Fin 3) (hj : j.val ≤ (D.lastIndex s).val)
    (t u : Interval) :
    C.weight s*|(embed D s j hj t:ℝ)-(embed D s j hj u:ℝ)| ≤
      (9/10 : ℝ)*(C.weight (D.target s j)*|(signed (D.reverse s j) t:ℝ)-(signed (D.reverse s j) u:ℝ)|) := by
  rw [embed_same_distance,signed_distance]
  have hc : C.weight s/denom D s ≤ (9/10 : ℝ)*C.weight (D.target s j) := by
    apply (div_le_iff₀ (denom_pos D s)).mpr
    nlinarith only [C.parameter_contraction s j hj]
  have hh := mul_le_mul_of_nonneg_right hc (abs_nonneg ((t:ℝ)-(u:ℝ)))
  calc
    _=(C.weight s/denom D s)*|(t:ℝ)-(u:ℝ)| := by ring
    _ ≤ _ := hh
    _ = _ := by ring

theorem ChainData.endpoint_fiber_bound (n : ℕ) (s : S) (k : Fin 2) (t : Interval)
    (he : curve D s t=D.point s k) : C.weight s*|(t:ℝ)-(endParam k:ℝ)| ≤ 10*(9/10 : ℝ)^n := by
  induction n generalizing s k t with
  | zero =>
    have h := mul_le_mul_of_nonneg_left (parameter_distance_le_one t (endParam k)) (C.weight_pos s).le
    simp only [pow_zero,mul_one]
    linarith [C.weight_le s]
  | succ n ih =>
    obtain ⟨j,hj,u,rfl⟩ := interval_coverage D s t
    rw [curve_embed] at he
    have hmem : D.point s k ∈ branchAffine (D.label s j) '' C.carrier (D.target s j) :=
      ⟨_,C.toCarrierData.curve_mem D _ _,he⟩
    have hj0 := C.endpoint_branch_only D s k j hj hmem
    have hep : branchAffine (D.label s j) (D.point (D.target s j) (slotEnd (D.reverse s j) k))=D.point s k := by
      simpa only [hj0] using endpoint_image D s k
    have hchild := branch_injective_plane (D.label s j) (curve_plane D _ _) (D.point_plane _ _) (he.trans hep.symm)
    have hb := ih (D.target s j) (slotEnd (D.reverse s j) k) (signed (D.reverse s j) u) hchild
    have hend : embed D s j hj (endParam k)=endParam k := by subst j; exact embed_endpoint D s k hj
    have hh := C.weighted_step D s j hj u (endParam k)
    rw [hend,signed_end] at hh
    rw [pow_succ]
    nlinarith

include C in
theorem ChainData.endpoint_fiber {s : S} {k : Fin 2} {t : Interval}
    (h : curve D s t=D.point s k) : t=endParam k := by
  have hz : C.weight s*|(t:ℝ)-(endParam k:ℝ)|=0 := by
    apply le_antisymm _ (mul_nonneg (C.weight_pos s).le (abs_nonneg _))
    by_contra hn
    have hp : 0<C.weight s*|(t:ℝ)-(endParam k:ℝ)| := lt_of_not_ge hn
    have ht : Tendsto (fun n : ℕ => 10*(9/10 : ℝ)^n) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(9/10 : ℝ)|<1)
      simpa using hpow.const_mul 10
    obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds hp)).exists
    exact (not_lt.mpr (C.endpoint_fiber_bound D n s k t h)) hn
  have hab : |(t:ℝ)-(endParam k:ℝ)|=0 := (mul_eq_zero.mp hz).resolve_left (C.weight_pos s).ne'
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hab))

end RauzyN4.VariableZipper
