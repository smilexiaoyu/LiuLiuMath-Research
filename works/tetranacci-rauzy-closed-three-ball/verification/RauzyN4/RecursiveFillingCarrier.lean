import RauzyN4.RecursiveFillingSpace

/-! Fixed-point filling stays in the original compact carriers. The initial
linear cone may leave them; exact original child inclusion and whole-tail
H-contraction force the fixed continuous square entirely back into them. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.RecursiveFill
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : BoundaryData S) (T : Operator D)

structure CarrierSystem (D : BoundaryData S) (T : Operator D) where
  K : S → Set R4
  compact : ∀ s,IsCompact (K s)
  nonempty : ∀ s,(K s).Nonempty
  plane : ∀ s,K s ⊆ stablePlane
  child : S → S → Z4 → Prop
  child_subset : ∀ s t l,child s t l → branchAffine l '' K t ⊆ K s
  form : ∀ F s x,(T.apply F).val s x ∈ K s ∨
    ∃ t l y,child s t l ∧ (T.apply F).val s x=branchAffine l (F.val t y)

variable (C : CarrierSystem D T)

theorem fixed_range_bound : ∃ B>0,∀ s (x : Square) (y : R4),y ∈ C.K s →
    ‖(fixed D T).val s x-y‖ ≤ B := by
  let W : Set R4 := ⋃ s : S,(fun z : R4 × R4 => z.1-z.2) ''
    (range ((fixed D T).val s) ×ˢ C.K s)
  have hc : IsCompact W := isCompact_iUnion (fun s =>
    ((isCompact_range ((fixed D T).val s).continuous).prod (C.compact s)).image
      (continuous_fst.sub continuous_snd))
  obtain ⟨B,hB,hbound⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨B,hB,?_⟩
  intro s x y hy
  exact hbound _ (mem_iUnion.mpr ⟨s,((fixed D T).val s x,y),⟨⟨x,rfl⟩,hy⟩,rfl⟩)

/-- At any requested depth either a fixed skeleton point has been reached,
or the full remaining difference is H^n of one bounded stable-plane vector. -/
theorem fixed_approximates_carrier (B : ℝ) (hB : 0≤B)
    (hb : ∀ s (x : Square) (y : R4),y ∈ C.K s → ‖(fixed D T).val s x-y‖ ≤ B)
    (n : ℕ) (s : S) (x : Square) :
    ∃ y ∈ C.K s,∃ z ∈ stablePlane,‖z‖ ≤ B ∧ (fixed D T).val s x-y=(H^[n]) z := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨y,hy⟩ := C.nonempty s
    exact ⟨y,hy,(fixed D T).val s x-y,
      stable_difference ((fixed D T).property.2 s x) (C.plane s hy),hb s x y hy,rfl⟩
  | succ n ih =>
    have hform := C.form (fixed D T) s x
    rw [fixed_one_step] at hform
    rcases hform with hk|⟨t,l,u,hc,he⟩
    · refine ⟨(fixed D T).val s x,hk,0,?_,by simpa using hB,?_⟩
      · change total (0:R4)=0
        simp [total]
      · rw [sub_self]
        simpa only [Hn_apply] using ((Hn (n+1)).map_zero).symm
    · obtain ⟨y,hy,z,hz,hbound,hxy⟩ := ih t u
      refine ⟨branchAffine l y,C.child_subset s t l hc ⟨y,hy,rfl⟩,z,hz,hbound,?_⟩
      rw [he,branchAffine_difference,hxy,Function.iterate_succ_apply']

theorem fixed_mem (s : S) (x : Square) : (fixed D T).val s x ∈ C.K s := by
  obtain ⟨B,hB,hbound⟩ := fixed_range_bound D T C
  apply (C.compact s).isClosed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1/9:ℝ)^n*B) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9:ℝ)|<1)
    simpa using hp.mul_const B
  obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨y,hy,z,hz,hzB,he⟩ := fixed_approximates_carrier D T C B hB.le hbound (16*n) s x
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm,he]
  exact lt_of_le_of_lt ((H_block_norm n hz).trans
    (mul_le_mul_of_nonneg_left hzB (by positivity))) hn

/-- An actual endpoint-fixed continuous contraction in the SAME original
carrier. There is no prior nullhomotopy, ANR, disk or ball assumption. -/
theorem exists_original_contraction (s : S) :
    ∃ H : (D.loop s).Homotopy (Path.refl (D.base s)),∀ x : Square,H x ∈ C.K s :=
  ⟨asHomotopy D (fixed D T) s,fun x => fixed_mem D T C s x⟩

end RauzyN4.RecursiveFill
