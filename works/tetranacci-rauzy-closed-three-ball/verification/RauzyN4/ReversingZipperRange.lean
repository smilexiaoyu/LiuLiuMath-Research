import RauzyN4.ReversingZipperCurve

/-! The continuous zipper curve has precisely the prescribed compact attractor
as image. No surjectivity assumption is hidden in the construction. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.ReversingZipper

variable (D : Data)

theorem interval_coverage (t : Interval) : ∃ i : Fin 3, ∃ u : Interval, embed i u=t := by
  by_cases h0 : (t : ℝ) ≤ 1/3
  · let u : Interval := ⟨3*(t : ℝ),by constructor <;> linarith [t.property.1]⟩
    refine ⟨0,u,?_⟩
    apply Subtype.ext
    simp [embed,u]
  · by_cases h1 : (t : ℝ) ≤ 2/3
    · let u : Interval := ⟨3*(t : ℝ)-1,by constructor <;> linarith⟩
      refine ⟨1,u,?_⟩
      apply Subtype.ext
      simp [embed,u]
    · let u : Interval := ⟨3*(t : ℝ)-2,by constructor <;> linarith [t.property.2]⟩
      refine ⟨2,u,?_⟩
      apply Subtype.ext
      simp [embed,u]

theorem curve_range_invariant :
    Set.range (curve D)=⋃ i : Fin 3,D.maps i '' Set.range (curve D) := by
  apply Set.Subset.antisymm
  · rintro z ⟨t,rfl⟩
    obtain ⟨i,u,he⟩ := interval_coverage t
    rw [← he,curve_embed]
    exact mem_iUnion.mpr ⟨i,curve D (orient i u),⟨orient i u,rfl⟩,rfl⟩
  · intro z hz
    obtain ⟨i,u,⟨t,rfl⟩,he⟩ := mem_iUnion.mp hz
    refine ⟨embed i (orient i t),?_⟩
    rw [curve_embed,orient_involutive]
    exact he

theorem compact_invariant_approx {A B : Set R4} (hA : IsCompact A) (hB : IsCompact B)
    (hBn : B.Nonempty)
    (hAi : A=⋃ i : Fin 3,D.maps i '' A) (hBi : B=⋃ i : Fin 3,D.maps i '' B)
    (n : ℕ) {x : R4} (hx : x ∈ A) :
    ∃ y ∈ B, dist x y ≤ (D.ratio : ℝ)^n * Metric.diam (A ∪ B) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,hy⟩ := hBn
    refine ⟨y,hy,?_⟩
    simpa only [pow_zero,one_mul] using
      Metric.dist_le_diam_of_mem (hA.union hB).isBounded (Or.inl hx) (Or.inr hy)
  | succ n ih =>
    have hxx := hx
    rw [hAi] at hxx
    obtain ⟨i,a,ha,hea⟩ := mem_iUnion.mp hxx
    obtain ⟨b,hb,hab⟩ := ih ha
    refine ⟨D.maps i b,?_,?_⟩
    · rw [hBi]
      exact mem_iUnion.mpr ⟨i,b,hb,rfl⟩
    · rw [← hea]
      calc
        dist (D.maps i a) (D.maps i b) ≤ (D.ratio : ℝ)*dist a b :=
          (D.lipschitz i).dist_le_mul a b
        _ ≤ (D.ratio : ℝ)*((D.ratio : ℝ)^n*Metric.diam (A ∪ B)) :=
          mul_le_mul_of_nonneg_left hab D.ratio.coe_nonneg
        _ = (D.ratio : ℝ)^(n+1)*Metric.diam (A ∪ B) := by rw [pow_succ]; ring

theorem compact_invariant_subset {A B : Set R4} (hA : IsCompact A) (hB : IsCompact B)
    (hBn : B.Nonempty)
    (hAi : A=⋃ i : Fin 3,D.maps i '' A) (hBi : B=⋃ i : Fin 3,D.maps i '' B) : A ⊆ B := by
  intro x hx
  have hc : x ∈ closure B := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hp : Tendsto (fun n : ℕ => (D.ratio : ℝ)^n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        (by simpa only [abs_of_nonneg D.ratio.coe_nonneg] using (NNReal.coe_lt_one.mpr D.ratio_lt_one))
    have ht : Tendsto (fun n : ℕ => (D.ratio : ℝ)^n*Metric.diam (A ∪ B)) atTop (𝓝 (0 : ℝ)) := by
      simpa using hp.mul_const (Metric.diam (A ∪ B))
    obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
    obtain ⟨y,hy,hxy⟩ := compact_invariant_approx D hA hB hBn hAi hBi n hx
    exact ⟨y,hy,lt_of_le_of_lt hxy hn⟩
  rwa [hB.isClosed.closure_eq] at hc

theorem compact_invariant_unique {A B : Set R4} (hA : IsCompact A) (hB : IsCompact B)
    (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hAi : A=⋃ i : Fin 3,D.maps i '' A) (hBi : B=⋃ i : Fin 3,D.maps i '' B) : A=B :=
  Set.Subset.antisymm (compact_invariant_subset D hA hB hBn hAi hBi)
    (compact_invariant_subset D hB hA hAn hBi hAi)

theorem curve_range_eq {S : Set R4} (hS : IsCompact S) (hn : S.Nonempty)
    (hi : S=⋃ i : Fin 3,D.maps i '' S) : Set.range (curve D)=S := by
  apply compact_invariant_unique D (isCompact_range (curve D).continuous) hS
    ⟨curve D leftEnd,leftEnd,rfl⟩ hn (curve_range_invariant D) hi

structure ChainData (D : Data) where
  set : Set R4
  compact : IsCompact set
  nonempty : set.Nonempty
  invariant : set=⋃ i : Fin 3,D.maps i '' set
  injective : ∀ i, Set.InjOn (D.maps i) set
  distinct : D.p ≠ D.q
  meet01 : (D.maps 0 '' set) ∩ (D.maps 1 '' set)={D.maps 0 D.q}
  meet12 : (D.maps 1 '' set) ∩ (D.maps 2 '' set)={D.maps 1 D.p}
  disjoint02 : Disjoint (D.maps 0 '' set) (D.maps 2 '' set)

variable {D}

theorem ChainData.curve_range (H : ChainData D) : Set.range (curve D)=H.set :=
  curve_range_eq D H.compact H.nonempty H.invariant

theorem ChainData.curve_mem (H : ChainData D) (t : Interval) : curve D t ∈ H.set :=
  H.curve_range ▸ Set.mem_range_self t

theorem ChainData.p_mem (H : ChainData D) : D.p ∈ H.set := by
  simpa only [curve_left] using H.curve_mem leftEnd

theorem ChainData.q_mem (H : ChainData D) : D.q ∈ H.set := by
  simpa only [curve_right] using H.curve_mem rightEnd

end RauzyN4.ReversingZipper
