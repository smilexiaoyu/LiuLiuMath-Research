import RauzyN4.ReversingZipperRange

/-! Injectivity of a zipper parameterization from exact end-to-end gluing.
The proof controls all depths; no finite drawing is used. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.ReversingZipper
variable {D : Data} (H : ChainData D)
include H

theorem ChainData.p_not_middle : D.p ∉ D.maps 1 '' H.set := by
  intro hp
  have hh : D.p ∈ (D.maps 0 '' H.set) ∩ (D.maps 1 '' H.set) :=
    ⟨⟨D.p,H.p_mem,D.first⟩,hp⟩
  rw [H.meet01] at hh
  have he : D.maps 0 D.p=D.maps 0 D.q := D.first.trans (Set.mem_singleton_iff.mp hh)
  exact H.distinct (H.injective 0 H.p_mem H.q_mem he)

theorem ChainData.p_not_last : D.p ∉ D.maps 2 '' H.set :=
  fun h => Set.disjoint_left.mp H.disjoint02 ⟨D.p,H.p_mem,D.first⟩ h

theorem ChainData.q_not_first : D.q ∉ D.maps 0 '' H.set :=
  fun h => Set.disjoint_left.mp H.disjoint02 h ⟨D.q,H.q_mem,D.last⟩

theorem ChainData.q_not_middle : D.q ∉ D.maps 1 '' H.set := by
  intro hq
  have hh : D.q ∈ (D.maps 1 '' H.set) ∩ (D.maps 2 '' H.set) :=
    ⟨hq,⟨D.q,H.q_mem,D.last⟩⟩
  rw [H.meet12] at hh
  have he : D.maps 2 D.q=D.maps 2 D.p :=
    D.last.trans ((Set.mem_singleton_iff.mp hh).trans D.seam12)
  exact H.distinct (H.injective 2 H.q_mem H.p_mem he).symm

theorem ChainData.left_fiber_bound (n : ℕ) (t : Interval) (ht : curve D t=D.p) :
    (t : ℝ) ≤ (1/3 : ℝ)^n := by
  induction n generalizing t with
  | zero => simpa using t.property.2
  | succ n ih =>
    obtain ⟨i,u,rfl⟩ := interval_coverage t
    rw [curve_embed] at ht
    fin_cases i <;> simp only [orient_zero,orient_one,orient_two] at ht
    · have hu : curve D u=D.p := H.injective 0 (H.curve_mem u) H.p_mem (ht.trans D.first.symm)
      have hb := ih u hu
      simp only [embed,Fin.val_zero,Nat.cast_zero,add_zero,pow_succ]
      linarith
    · exact (H.p_not_middle ⟨curve D (flip u),H.curve_mem (flip u),ht⟩).elim
    · exact (H.p_not_last ⟨curve D u,H.curve_mem u,ht⟩).elim

theorem ChainData.right_fiber_bound (n : ℕ) (t : Interval) (ht : curve D t=D.q) :
    1-(t : ℝ) ≤ (1/3 : ℝ)^n := by
  induction n generalizing t with
  | zero => simp only [pow_zero]; linarith [t.property.1]
  | succ n ih =>
    obtain ⟨i,u,rfl⟩ := interval_coverage t
    rw [curve_embed] at ht
    fin_cases i <;> simp only [orient_zero,orient_one,orient_two] at ht
    · exact (H.q_not_first ⟨curve D u,H.curve_mem u,ht⟩).elim
    · exact (H.q_not_middle ⟨curve D (flip u),H.curve_mem (flip u),ht⟩).elim
    · have hu : curve D u=D.q := H.injective 2 (H.curve_mem u) H.q_mem (ht.trans D.last.symm)
      have hb := ih u hu
      norm_num [embed,pow_succ]
      linarith

theorem ChainData.left_fiber {t : Interval} (ht : curve D t=D.p) : t=leftEnd := by
  apply Subtype.ext
  change (t : ℝ)=0
  apply le_antisymm _ t.property.1
  by_contra h
  have hp : 0 < (t : ℝ) := lt_of_not_ge h
  have hpow : Tendsto (fun n : ℕ => (1/3 : ℝ)^n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num [abs_div])
  obtain ⟨n,hn⟩ := (hpow.eventually (Iio_mem_nhds hp)).exists
  exact (not_lt.mpr (H.left_fiber_bound n t ht)) hn

theorem ChainData.right_fiber {t : Interval} (ht : curve D t=D.q) : t=rightEnd := by
  apply Subtype.ext
  change (t : ℝ)=1
  apply le_antisymm t.property.2
  by_contra h
  have hp : 0 < 1-(t : ℝ) := by linarith
  have hpow : Tendsto (fun n : ℕ => (1/3 : ℝ)^n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num [abs_div])
  obtain ⟨n,hn⟩ := (hpow.eventually (Iio_mem_nhds hp)).exists
  exact (not_lt.mpr (H.right_fiber_bound n t ht)) hn

theorem ChainData.same_at_seam01 (t u : Interval)
    (h : D.maps 0 (curve D t)=D.maps 1 (curve D (flip u))) : embed 0 t=embed 1 u := by
  have hx : D.maps 0 (curve D t) ∈ (D.maps 0 '' H.set) ∩ (D.maps 1 '' H.set) :=
    ⟨⟨curve D t,H.curve_mem t,rfl⟩,⟨curve D (flip u),H.curve_mem _,h.symm⟩⟩
  rw [H.meet01] at hx
  have ht : curve D t=D.q := H.injective 0 (H.curve_mem _) H.q_mem (Set.mem_singleton_iff.mp hx)
  have hu : curve D (flip u)=D.q := H.injective 1 (H.curve_mem _) H.q_mem
    (h.symm.trans ((Set.mem_singleton_iff.mp hx).trans D.seam01))
  have hul : u=leftEnd := by
    have hh := congrArg flip (H.right_fiber hu)
    simpa only [flip_flip,flip_right] using hh
  rw [H.right_fiber ht,hul]
  apply Subtype.ext
  norm_num [embed,leftEnd,rightEnd]

theorem ChainData.same_at_seam12 (t u : Interval)
    (h : D.maps 1 (curve D (flip t))=D.maps 2 (curve D u)) : embed 1 t=embed 2 u := by
  have hx : D.maps 1 (curve D (flip t)) ∈ (D.maps 1 '' H.set) ∩ (D.maps 2 '' H.set) :=
    ⟨⟨curve D (flip t),H.curve_mem _,rfl⟩,⟨curve D u,H.curve_mem _,h.symm⟩⟩
  rw [H.meet12] at hx
  have ht : curve D (flip t)=D.p := H.injective 1 (H.curve_mem _) H.p_mem (Set.mem_singleton_iff.mp hx)
  have hu : curve D u=D.p := H.injective 2 (H.curve_mem _) H.p_mem
    (h.symm.trans ((Set.mem_singleton_iff.mp hx).trans D.seam12))
  have htr : t=rightEnd := by
    have hh := congrArg flip (H.left_fiber ht)
    simpa only [flip_flip,flip_left] using hh
  rw [htr,H.left_fiber hu]
  apply Subtype.ext
  norm_num [embed,leftEnd,rightEnd]

theorem ChainData.not_same_first_last (t u : Interval) :
    D.maps 0 (curve D t) ≠ D.maps 2 (curve D u) := by
  intro h
  exact Set.disjoint_left.mp H.disjoint02
    ⟨curve D t,H.curve_mem t,rfl⟩ ⟨curve D u,H.curve_mem u,h.symm⟩

theorem ChainData.distinct_branches_equal (i j : Fin 3) (hij : i ≠ j) (t u : Interval)
    (h : D.maps i (curve D (orient i t))=D.maps j (curve D (orient j u))) : embed i t=embed j u := by
  fin_cases i <;> fin_cases j <;> simp only [orient_zero,orient_one,orient_two] at h
  · exact (hij rfl).elim
  · exact H.same_at_seam01 t u h
  · exact (H.not_same_first_last t u h).elim
  · exact (H.same_at_seam01 u t h.symm).symm
  · exact (hij rfl).elim
  · exact H.same_at_seam12 t u h
  · exact (H.not_same_first_last u t h.symm).elim
  · exact (H.same_at_seam12 u t h.symm).symm
  · exact (hij rfl).elim

theorem ChainData.fiber_bound (n : ℕ) (t u : Interval) (h : curve D t=curve D u) :
    |(t : ℝ)-(u : ℝ)| ≤ (1/3 : ℝ)^n := by
  induction n generalizing t u with
  | zero =>
    rw [pow_zero,abs_le]
    constructor <;> linarith [t.property.1,t.property.2,u.property.1,u.property.2]
  | succ n ih =>
    obtain ⟨i,a,rfl⟩ := interval_coverage t
    obtain ⟨j,b,rfl⟩ := interval_coverage u
    rw [curve_embed,curve_embed] at h
    by_cases hij : i=j
    · subst j
      have hab : curve D (orient i a)=curve D (orient i b) := H.injective i (H.curve_mem _) (H.curve_mem _) h
      have hh := ih (orient i a) (orient i b) hab
      rw [orient_dist] at hh
      change |((a : ℝ)+(i : ℝ))/3-((b : ℝ)+(i : ℝ))/3| ≤ _
      have he : ((a : ℝ)+(i : ℝ))/3-((b : ℝ)+(i : ℝ))/3=((a : ℝ)-(b : ℝ))/3 := by ring
      rw [he,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<3),pow_succ]
      linarith
    · rw [H.distinct_branches_equal i j hij a b h,sub_self,abs_zero]
      positivity

theorem ChainData.curve_injective : Function.Injective (curve D) := by
  intro t u h
  have ha : |(t : ℝ)-(u : ℝ)|=0 := by
    apply le_antisymm _ (abs_nonneg _)
    by_contra hn
    have hp : 0 < |(t : ℝ)-(u : ℝ)| := lt_of_not_ge hn
    have hpow : Tendsto (fun n : ℕ => (1/3 : ℝ)^n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num [abs_div])
    obtain ⟨n,hn⟩ := (hpow.eventually (Iio_mem_nhds hp)).exists
    exact (not_lt.mpr (H.fiber_bound n t u h)) hn
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp ha))


def ChainData.parameterization : Interval → H.set := fun t => ⟨curve D t,H.curve_mem t⟩

theorem ChainData.parameterization_continuous : Continuous H.parameterization :=
  (curve D).continuous.subtype_mk _

theorem ChainData.parameterization_bijective : Function.Bijective H.parameterization := by
  constructor
  · intro t u h
    exact H.curve_injective (congrArg Subtype.val h)
  · rintro ⟨z,hz⟩
    rw [← H.curve_range] at hz
    obtain ⟨t,ht⟩ := hz
    exact ⟨t,Subtype.ext ht⟩

/-- A genuine interval homeomorphism, not only a continuous surjection. -/
def ChainData.homeomorph : Interval ≃ₜ H.set :=
  Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective H.parameterization H.parameterization_bijective)
    H.parameterization_continuous H.parameterization_continuous.isClosedMap

@[simp] theorem ChainData.homeomorph_apply (t : Interval) :
    (H.homeomorph t : R4)=curve D t := rfl

@[simp] theorem ChainData.homeomorph_left : (H.homeomorph leftEnd : R4)=D.p := curve_left D
@[simp] theorem ChainData.homeomorph_right : (H.homeomorph rightEnd : R4)=D.q := curve_right D

end RauzyN4.ReversingZipper
