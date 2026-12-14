import AGeometryStages

/-! The four labels are four genuinely different translation prototiles.
This excludes an interpretation as redundant colours on the same support. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

private theorem K_vertical_span_le {i j : Label} {t : P}
    (h : ∀ p ∈ K i, p+t ∈ K j) : vLength i.2 ≤ vLength j.2 := by
  have hp0 : point 1 0 ∈ K i := by
    apply K_core <;> simp only [point_re,point_im]
    · rfl
    · linarith [hLength_ge_one i.1]
    · rfl
    · exact (vLength_pos i.2).le
  have hp1 : point 1 (vLength i.2) ∈ K i := by
    apply K_core <;> simp only [point_re,point_im]
    · rfl
    · linarith [hLength_ge_one i.1]
    · exact (vLength_pos i.2).le
    · rfl
  have h0 := (K_bounds (h _ hp0)).2.1
  have h1 := (K_bounds (h _ hp1)).2.2
  simp only [Complex.add_im,point_im,zero_add] at h0 h1
  linarith

private theorem K_long_cannot_translate_into_short {i j : Label} {t : P}
    (hi : i.1=0) (hj : j.1=1) (h : ∀ p ∈ K i, p+t ∈ K j) : False := by
  have hli : hLength i.1=alpha := by simp [hLength,hi]
  have hlj : hLength j.1=1 := by norm_num [hLength,hj]
  have hp0 : point 1 0 ∈ K i := by
    apply K_core <;> simp only [point_re,point_im]
    · rfl
    · rw [hli]; linarith [two_lt_alpha]
    · rfl
    · exact (vLength_pos i.2).le
  have hp1 : point (2*alpha) 0 ∈ K i := by
    apply K_core <;> simp only [point_re,point_im]
    · linarith [two_lt_alpha]
    · rw [hli]
    · rfl
    · exact (vLength_pos i.2).le
  have h0 := (K_bounds (h _ hp0)).1.1
  have h1 := (K_bounds (h _ hp1)).1.2
  simp only [Complex.add_re,point_re,hlj] at h0 h1
  linarith [two_lt_alpha]

/-- An actual translation of supports can identify only the same prototype. -/
theorem K_translation_type (i j : Label) (t : P)
    (h : ∀ p : P, p ∈ K i ↔ p+t ∈ K j) : i=j := by
  have hf : ∀ p ∈ K i, p+t ∈ K j := fun p hp => (h p).mp hp
  have hr : ∀ p ∈ K j, p+(-t) ∈ K i := by
    intro p hp
    apply (h (p+(-t))).mpr
    simpa using hp
  have hv := K_vertical_span_le hf
  have hv' := K_vertical_span_le hr
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  apply Prod.ext
  · fin_cases a <;> fin_cases c
    · rfl
    · exact (K_long_cannot_translate_into_short rfl rfl hf).elim
    · exact (K_long_cannot_translate_into_short rfl rfl hr).elim
    · rfl
  · fin_cases b <;> fin_cases d
    · rfl
    · norm_num [vLength] at hv
      linarith [one_lt_beta]
    · norm_num [vLength] at hv'
      linarith [one_lt_beta]
    · rfl

theorem K_injective : Function.Injective K := by
  intro i j h
  apply K_translation_type i j 0
  intro p
  simp [h]

theorem exactly_four_translation_prototypes :
    Fintype.card Label=4 ∧ ∀ (i j : Label) (t : P),
      (∀ p : P, p ∈ K i ↔ p+t ∈ K j) → i=j :=
  ⟨by decide,K_translation_type⟩

#print axioms K_translation_type
#print axioms exactly_four_translation_prototypes
end Aperiodic76.Concrete
