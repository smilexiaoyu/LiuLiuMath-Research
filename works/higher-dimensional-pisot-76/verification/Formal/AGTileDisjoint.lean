import AGTileEquation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual disjoint interiors. The argument avoids finitely many vertical
cuts at one depth and lets the horizontal tail padding be smaller than an
open overlap. No image, floating point test, or area heuristic is used. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

theorem norm_point_vertical (y : ℝ) : ‖point 0 y‖ = |y| := by
  have he : point 0 y = (y:ℂ)*Complex.I := by apply Complex.ext <;> simp [point]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]

theorem K_interior_height {i : Label} {p : P} (hp : p ∈ interior (K i)) :
    0 < p.im ∧ p.im < vLength i.2 := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hhalf : 0 < ε/2 := half_pos hε
  have hplus : p+point 0 (ε/2) ∈ Metric.ball p ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_point_vertical,
      abs_of_pos hhalf]
    linarith
  have hminus : p+point 0 (-ε/2) ∈ Metric.ball p ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_point_vertical]
    rw [show -ε/2 = -(ε/2) by ring,abs_neg,abs_of_pos hhalf]
    linarith
  have hu := (K_bounds (hb hplus)).2.2
  have hl := (K_bounds (hb hminus)).2.1
  simp only [Complex.add_im,point_im] at hu hl
  constructor <;> linarith

def cutHeights (j : Fin 2) (n : ℕ) : Set ℝ :=
  (fun t : Fin 2 × (ℝ × ℝ) => (t.2.1+vLength t.1)/beta^n) ''
    {t | VPath j n t.1 t.2.1 t.2.2}

theorem cutHeights_finite (j : Fin 2) (n : ℕ) : (cutHeights j n).Finite :=
  (VPath.finite j n).image _

theorem VPath.below_end {j k : Fin 2} {n : ℕ} {y h t : ℝ}
    (p : VPath j n k y h) (ht : t ∉ cutHeights j n)
    (hb : beta^n*t ≤ y+vLength k) : beta^n*t < y+vLength k := by
  apply lt_of_le_of_ne hb
  intro he
  apply ht
  refine ⟨(k,(y,h)),p,?_⟩
  apply (div_eq_iff (pow_ne_zero n beta_ne_zero)).2
  simpa [mul_comm] using he.symm

private theorem point_near (p : P) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : |t-p.im| < δ) (s : ℝ) (hs : |s| ≤ δ) :
    dist (point (p.re+s) t) p < 3*δ := by
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  simp only [Complex.sub_re,Complex.sub_im,point_re,point_im,add_sub_cancel_left]
  linarith

theorem K_horizontal_disjoint (i k j : Fin 2) (a b : ℝ)
    (hab : a+2*hLength i ≤ b) {p : P}
    (ha : p-point a 0 ∈ interior (K (i,j)))
    (hb : p-point b 0 ∈ interior (K (k,j))) : False := by
  let U : Set P := {q | q-point a 0 ∈ interior (K (i,j)) ∧
    q-point b 0 ∈ interior (K (k,j))}
  have hU : IsOpen U :=
    (isOpen_interior.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_interior.preimage (continuous_id.sub continuous_const))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU p ⟨ha,hb⟩
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/δ) one_lt_alpha
  have hscale : 1 < alpha^n*δ := (div_lt_iff₀ hδ).1 hn
  have hinf : (Ioo (p.im-δ) (p.im+δ)).Infinite :=
    Set.Ioo_infinite (by linarith)
  have hex : ∃ t ∈ Ioo (p.im-δ) (p.im+δ), t ∉ cutHeights j n := by
    by_contra! h
    exact hinf ((cutHeights_finite j n).subset h)
  obtain ⟨t,ht,htnot⟩ := hex
  have hclose : |t-p.im| < δ := by rw [abs_lt]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hL : point (p.re-δ) t ∈ U := by
    apply hball
    apply (point_near p hδ hclose (-δ) (by simp [abs_of_pos hδ])).trans_le
    dsimp [δ]
    linarith
  have hR : point (p.re+δ) t ∈ U := by
    apply hball
    apply (point_near p hδ hclose δ (by simp [abs_of_pos hδ])).trans_le
    dsimp [δ]
    linarith
  obtain ⟨i₁,y₁,h₁,hp₁,hv₁,hv₁',hx₁,hx₁'⟩ :=
    (interior_subset hR.1 : point (p.re+δ) t-point a 0 ∈ K (i,j)) n
  obtain ⟨i₂,y₂,h₂,hp₂,hv₂,hv₂',hx₂,hx₂'⟩ :=
    (interior_subset hL.2 : point (p.re-δ) t-point b 0 ∈ K (k,j)) n
  simp only [Complex.sub_re,Complex.sub_im,point_re,point_im,sub_zero] at *
  obtain ⟨_,_,he⟩ := hp₁.intervals hp₂
    ⟨hv₁,hp₁.below_end htnot hv₁'⟩ ⟨hv₂,hp₂.below_end htnot hv₂'⟩
  have hp : 0 ≤ alpha^n := (pow_pos alpha_pos n).le
  have hmul := mul_nonneg hp (sub_nonneg.mpr hab)
  nlinarith

theorem h_digit_order {i : Fin 2} {a b : Fin 2 × QR}
    (ha : a ∈ hDigits i) (hb : b ∈ hDigits i) :
    a=b ∨ 2*eval alpha a.2+2*hLength a.1 ≤ 2*eval alpha b.2 ∨
      2*eval alpha b.2+2*hLength b.1 ≤ 2*eval alpha a.2 := by
  fin_cases i
  · norm_num [hDigits] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      norm_num [hLength,eval] <;> first | left; nlinarith [alpha_pos] | right; nlinarith [alpha_pos]
  · norm_num [hDigits] at ha hb
    exact Or.inl (ha.trans hb.symm)

theorem K_disjoint (i : Label) (d : Tile) (hd : d ∈ digits i)
    (e : Tile) (he : e ∈ digits i) (p : P)
    (hx : p-d.2 ∈ interior (K d.1))
    (hy : p-e.2 ∈ interior (K e.1)) : d=e := by
  obtain ⟨a,ha,v,hv,rfl⟩ := mem_digits.mp hd
  obtain ⟨b,hb,w,hw,rfl⟩ := mem_digits.mp he
  obtain ⟨h₁,h₂⟩ := K_interior_height hx
  obtain ⟨h₃,h₄⟩ := K_interior_height hy
  simp only [digitMap,Complex.sub_im,point_im] at h₁ h₂ h₃ h₄
  have heq : v=w := v_digit_unique hv hw (t := p.im)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  subst w
  have hs (h : Fin 2 × QR) :
      p-point (v.2.2:ℝ) v.2.1-point (2*eval alpha h.2) 0 = p-(digitMap (h,v)).2 := by
    apply Complex.ext <;> simp [digitMap,point] <;> ring
  rcases h_digit_order ha hb with heq | ho | ho
  · subst b; rfl
  · exfalso
    apply K_horizontal_disjoint a.1 b.1 v.1 (2*eval alpha a.2) (2*eval alpha b.2) ho
      (p := p-point (v.2.2:ℝ) v.2.1)
    · rw [hs]; exact hx
    · rw [hs]; exact hy
  · exfalso
    apply K_horizontal_disjoint b.1 a.1 v.1 (2*eval alpha b.2) (2*eval alpha a.2) ho
      (p := p-point (v.2.2:ℝ) v.2.1)
    · rw [hs]; exact hy
    · rw [hs]; exact hx

#print axioms K_disjoint
end Aperiodic76.Concrete
