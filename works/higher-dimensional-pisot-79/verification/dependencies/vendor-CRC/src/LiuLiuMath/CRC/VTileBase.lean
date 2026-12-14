import LiuLiuMath.CRC.PhysicalAPI

/-! # Occurrences in the physical suspension -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Filter Topology Suspension
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}

/-- The base symbol sequence at a vertex is unambiguous, including at the seam. -/
lemma origin_injective (S : RealSubstitution A) : Function.Injective S.origin := by
  classical
  let D := (symbolic S.σ).shift
  let f (p : Strip S.physicalRoof) :=
    if fraction p = 1 then D p.val.1 else p.val.1
  have eq : ∀ p q, Seam D S.physicalRoof p q → f p = f q := by
    rintro _ _ ⟨x⟩
    unfold f
    rw [fraction_point, fraction_point, ite_eq_left rfl, ite_eq_right zero_ne_one]
    rfl
  let F : S.hull → Subshift S.σ := Quot.lift f eq
  have left (x : Subshift S.σ) : F (S.origin x) = x := by
    change f (point S.physicalRoof x 0) = x
    unfold f
    rw [fraction_point,ite_eq_right zero_ne_one]
    rfl
  exact Function.LeftInverse.injective left

lemma step (hv : S.Physical v) (x : Subshift S.σ) :
    v (S.ℓ (x.val 0)) (S.origin x) = S.origin ((symbolic S.σ).shift x) := by
  have h := hv x 1
  rw [show (1 : unitInterval).val = 1 from rfl, one_mul] at h
  exact h.trans (seam _ _ _)

lemma no_return (hv : S.Physical v) {x y : Subshift S.σ} {s : ℝ}
    (hs : 0 ≤ s) (hlt : s < S.ℓ (x.val 0)) (h : v s (S.origin x) = S.origin y) :
    s = 0 ∧ x = y := by
  have hp := S.pos (x.val 0)
  let t : unitInterval := ⟨s / S.ℓ (x.val 0), div_nonneg hs hp.le,
    ((div_lt_one hp).mpr hlt).le⟩
  have et : t.val * S.ℓ (x.val 0) = s := div_mul_cancel₀ _ hp.ne'
  have he := hv x t
  rw [et,h] at he
  have ht : t = 0 := phase_inj (symbolic S.σ).shift S.physicalRoof
    ((div_lt_one hp).mpr hlt) zero_lt_one (congrArg _ he.symm)
  rw [ht,show (0 : unitInterval).val = 0 from rfl,zero_mul] at et
  rw [← et,v.map_zero_apply] at h
  exact ⟨et.symm,origin_injective S h⟩

theorem center (hv : S.Physical v) (p : S.hull) :
    ∃ u a, S.At v p u a ∧ u ≤ 0 ∧ 0 < u + S.ℓ a := by
  obtain ⟨x,t,rfl,ht⟩ := half_open (symbolic S.σ).shift S.physicalRoof p
  rw [← hv x t]
  refine ⟨-(t.val * S.ℓ (x.val 0)),x.val 0,⟨x,?_,rfl⟩,
    neg_nonpos.mpr (mul_nonneg t.property.1 (S.pos _).le),?_⟩
  · rw [← v.map_add,neg_add_cancel,v.map_zero_apply]
  · linarith [mul_lt_of_lt_one_left (S.pos (x.val 0)) ht]

theorem realizes [Finite A] (v : Flow ℝ S.hull) (prim : Primitive S.σ) (hρ : 1 < S.ρ) (a : A) :
    ∃ p, S.At v p 0 a := by
  have h := symbolic_realizes (interior_of_primitive prim ((S.lengthAction a).growing hρ))
    (S.lengthAction a).nonempty_block
  obtain ⟨x,hx⟩ := h [a] ⟨0,a,[],[],rfl⟩
  exact ⟨S.origin x,x,v.map_zero_apply _,hx.1⟩

theorem next (hv : S.Physical v) {p : S.hull} {u : ℝ} {a : A}
    (h : S.At v p u a) : ∃ b, S.At v p (u + S.ℓ a) b := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨_,(symbolic S.σ).shift x,?_,rfl⟩
  rw [add_comm,v.map_add,hx,step hv]

theorem moved {p : S.hull} {u : ℝ} {a : A} (h : S.At v p u a) (t : ℝ) :
    S.At v (v t p) (u-t) a := by
  obtain ⟨x,hx,ha⟩ := h
  exact ⟨x,by rw [← v.map_add,sub_add_cancel,hx],ha⟩

lemma unique_of_le (hv : S.Physical v) {p : S.hull} {u w : ℝ} {a b : A}
    (hu : S.At v p u a) (hw : S.At v p w b) (hle : u ≤ w) (hlt : w < u + S.ℓ a) :
    u = w ∧ a = b := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hw
  have h : v (w-u) (S.origin x) = S.origin y := by
    rw [← hx,← v.map_add,sub_add_cancel,hy]
  obtain ⟨he,rfl⟩ := no_return hv (sub_nonneg.mpr hle) (by linarith) h
  exact ⟨(sub_eq_zero.mp he).symm,rfl⟩

theorem unique (hv : S.Physical v) {x : S.hull} {u w : ℝ} {a b : A} {t : ℝ}
    (hu : S.At v x u a) (hw : S.At v x w b)
    (ht : t ∈ Ico u (u + S.ℓ a)) (ht' : t ∈ Ico w (w + S.ℓ b)) :
    u = w ∧ a = b := by
  rcases le_total u w with h|h
  · exact unique_of_le hv hu hw h (lt_of_le_of_lt ht'.1 ht.2)
  · obtain ⟨e,f⟩ := unique_of_le hv hw hu h (lt_of_le_of_lt ht.1 ht'.2)
    exact ⟨e.symm,f.symm⟩

lemma at_zero (v : Flow ℝ S.hull) (x : Subshift S.σ) :
    S.At v (S.origin x) 0 (x.val 0) :=
  ⟨x,v.map_zero_apply _,rfl⟩

end LiuLiuMath.CRC.RealSubstitution.VTile
