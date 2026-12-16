import RauzyN4.BoundedLoopOperator

/-! Uncountably many loop indices cause no gap: the fixed family is uniformly
bounded and each square is continuous. Every full fixed square is in its
original closed carrier, even though the initial ambient cones need not be. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AllLoopFill
set_option maxHeartbeats 4000000
variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
variable (D : BoundaryData S) (C : Carriers S)
variable (T : ∀ s,Template D C s (D.loop s) (Path.refl (D.base s)))

abbrev fixedFamily : Space D := fixed D (templateOperator D C T)

theorem fixed_alternative (s : S) (x : Square) :
    (fixedFamily D C T).val s x ∈ C.K s ∨
    ∃ t l y,C.child s t l ∧
      (fixedFamily D C T).val s x=branchAffine l ((fixedFamily D C T).val t y) := by
  have hfix := congrArg (fun F : Space D => F.val s x) (fixed_one_step D (templateOperator D C T))
  change (T s).run (fixedFamily D C T) x=(fixedFamily D C T).val s x at hfix
  rcases (T s).rule x with ⟨v,hv,he⟩|⟨t,l,y,hl,he⟩
  · left
    have hf : (T s).run (fixedFamily D C T) x=v := he (fixedFamily D C T)
    rw [← hfix,hf]
    exact hv
  · exact Or.inr ⟨t,l,y,hl,hfix.symm.trans (he (fixedFamily D C T))⟩

theorem fixed_difference_bound (s : S) (x : Square) (y : R4) (hy : y ∈ C.K s) :
    ‖(fixedFamily D C T).val s x-y‖ ≤ ‖(fixedFamily D C T).val‖+C.bound :=
  (norm_sub_le _ _).trans (add_le_add (family_norm_bound D _ s x) (C.norm_le s y hy))

theorem fixed_approximates (n : ℕ) (s : S) (x : Square) :
    ∃ y ∈ C.K s,∃ z ∈ stablePlane,‖z‖ ≤ ‖(fixedFamily D C T).val‖+C.bound ∧
      (fixedFamily D C T).val s x-y=(H^[n]) z := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨y,hy⟩ := C.nonempty s
    exact ⟨y,hy,(fixedFamily D C T).val s x-y,
      stable_difference ((fixedFamily D C T).property.2 s x) (C.plane s hy),
      fixed_difference_bound D C T s x y hy,rfl⟩
  | succ n ih =>
    rcases fixed_alternative D C T s x with hk|⟨t,l,u,hl,he⟩
    · refine ⟨(fixedFamily D C T).val s x,hk,0,?_,?_,?_⟩
      · change total (0:R4)=0
        simp [total]
      · simpa only [norm_zero] using add_nonneg (norm_nonneg (fixedFamily D C T).val) C.bound_nonneg
      · rw [sub_self]
        simpa only [Hn_apply] using ((Hn (n+1)).map_zero).symm
    · obtain ⟨y,hy,z,hz,hb,hxy⟩ := ih t u
      exact ⟨branchAffine l y,C.child_subset s t l hl ⟨y,hy,rfl⟩,z,hz,hb,
        by rw [he,branchAffine_difference,hxy,Function.iterate_succ_apply']⟩

theorem fixed_in_original_carrier (s : S) (x : Square) : (fixedFamily D C T).val s x ∈ C.K s := by
  apply (C.compact s).isClosed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1/9:ℝ)^n*(‖(fixedFamily D C T).val‖+C.bound)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9:ℝ)|<1)
    simpa using hp.mul_const (‖(fixedFamily D C T).val‖+C.bound)
  obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨y,hy,z,hz,hb,he⟩ := fixed_approximates D C T (16*n) s x
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm,he]
  exact lt_of_le_of_lt ((H_block_norm n hz).trans (mul_le_mul_of_nonneg_left hb (by positivity))) hn

include T in
/-- Simultaneous actual contractions, with no finite-index hypothesis and no
initial contraction in the desired carrier. It still requires concrete finite
templates; those must separately be constructed for the original loops. -/
theorem fill_all_from_templates : ∀ s,
    ∃ K : (D.loop s).Homotopy (Path.refl (D.base s)),∀ x : Square,K x ∈ C.K s :=
  fun s => ⟨asHomotopy D (fixedFamily D C T) s,fun x => fixed_in_original_carrier D C T s x⟩

end RauzyN4.AllLoopFill
