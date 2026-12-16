import RauzyN4.ColouredPairDynamics

/-! A uniform original-space comparison theorem for finite graph-directed
families. Compactness and the proved 16-step stable contraction discharge
ALL depths. The right family need not be known to equal an attractor first. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

theorem branchAffine_difference (l : Z4) (x y : R4) :
    branchAffine l x-branchAffine l y=H (x-y) := by
  change (proj l+H x)-(proj l+H y)=H (x-y)
  have h : H (x-y)=H x-H y := by simp [H,M_sub,P_sub]
  rw [h]
  abel

/-- One-sided coinductive inclusion. No topology label, finite approximation,
or external certificate truth value is part of the hypotheses. -/
theorem graph_directed_compact_inclusion {S : Type*} [Finite S]
    (K F : S → Set R4) (Step : S → S → Z4 → Prop)
    (hK : ∀ s,IsCompact (K s)) (hKP : ∀ s,K s ⊆ stablePlane)
    (hF : ∀ s,IsClosed (F s)) (hFN : ∀ s,(F s).Nonempty) (hFP : ∀ s,F s ⊆ stablePlane)
    (hcover : ∀ s,∀ x ∈ K s,∃ t l,Step s t l ∧ x ∈ branchAffine l '' K t)
    (hpost : ∀ s t l,Step s t l → branchAffine l '' F t ⊆ F s) :
    ∀ s,K s ⊆ F s := by
  classical
  choose anchor hanchor using hFN
  have hc : IsCompact (⋃ s,K s) := isCompact_iUnion hK
  obtain ⟨MK,hMK⟩ := hc.isBounded.exists_norm_le
  obtain ⟨MF,hMF⟩ := (Set.finite_range anchor).isCompact.isBounded.exists_norm_le
  let M : ℝ := MK+MF
  have approx (n : ℕ) : ∀ s,∀ x ∈ K s,∃ y ∈ F s,
      ∃ z ∈ stablePlane,‖z‖≤M ∧ x-y=(H^[n]) z := by
    induction n with
    | zero =>
      intro s x hx
      refine ⟨anchor s,hanchor s,x-anchor s,stable_difference (hKP s hx) (hFP s (hanchor s)),?_,rfl⟩
      exact (norm_sub_le _ _).trans (add_le_add (hMK _ (mem_iUnion.mpr ⟨s,hx⟩)) (hMF _ ⟨s,rfl⟩))
    | succ n ih =>
      intro s x hx
      obtain ⟨t,l,hs,y,hy,hxy⟩ := hcover s x hx
      obtain ⟨u,hu,z,hz,hbound,he⟩ := ih t y hy
      refine ⟨branchAffine l u,hpost s t l hs ⟨u,hu,rfl⟩,z,hz,hbound,?_⟩
      rw [← hxy,branchAffine_difference,he,Function.iterate_succ_apply']
  intro s x hx
  apply (hF s).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*M) atTop (𝓝 (0:ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9:ℝ)|<1)
    simpa using h.mul_const M
  obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨y,hy,z,hz,hbound,he⟩ := approx (16*n) s x hx
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm,he]
  exact lt_of_le_of_lt ((H_block_norm n hz).trans
    (mul_le_mul_of_nonneg_left hbound (by positivity))) hn

/-- A family of compact candidates with the identical full equations is
unique, even when a single application of H is not contracting in the norm. -/
theorem graph_directed_compact_unique {S : Type*} [Finite S]
    (K F : S → Set R4) (Step : S → S → Z4 → Prop)
    (hK : ∀ s,IsCompact (K s)) (hKN : ∀ s,(K s).Nonempty) (hKP : ∀ s,K s ⊆ stablePlane)
    (hF : ∀ s,IsCompact (F s)) (hFN : ∀ s,(F s).Nonempty) (hFP : ∀ s,F s ⊆ stablePlane)
    (hKeq : ∀ s,K s=⋃ t : S,⋃ l : Z4,⋃ (_ : Step s t l),branchAffine l '' K t)
    (hFeq : ∀ s,F s=⋃ t : S,⋃ l : Z4,⋃ (_ : Step s t l),branchAffine l '' F t) :
    ∀ s,K s=F s := by
  have cover {G : S → Set R4} (hG : ∀ s,G s=⋃ t : S,⋃ l : Z4,⋃ (_ : Step s t l),branchAffine l '' G t) :
      ∀ s,∀ x ∈ G s,∃ t l,Step s t l ∧ x ∈ branchAffine l '' G t := by
    intro s x hx
    rw [hG s] at hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    obtain ⟨l,h,hx⟩ := mem_iUnion₂.mp ht
    exact ⟨t,l,h,hx⟩
  have post {G : S → Set R4} (hG : ∀ s,G s=⋃ t : S,⋃ l : Z4,⋃ (_ : Step s t l),branchAffine l '' G t) :
      ∀ s t l,Step s t l → branchAffine l '' G t ⊆ G s := by
    intro s t l h x hx
    rw [hG s]
    exact mem_iUnion.mpr ⟨t,mem_iUnion₂.mpr ⟨l,h,hx⟩⟩
  intro s
  exact Set.Subset.antisymm
    (graph_directed_compact_inclusion K F Step hK hKP (fun s => (hF s).isClosed) hFN hFP (cover hKeq) (post hFeq) s)
    (graph_directed_compact_inclusion F K Step hF hFP (fun s => (hK s).isClosed) hKN hKP (cover hFeq) (post hKeq) s)

end RauzyN4
