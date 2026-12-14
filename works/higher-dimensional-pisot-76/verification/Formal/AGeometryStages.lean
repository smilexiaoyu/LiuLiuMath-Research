import APathObstruction
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Closed finite vertical-address bands. Every boundary address is retained.
The width padding tends to zero after undoing the actual expansion. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

def hLength (i : Fin 2) : ℝ := if i=0 then alpha else 1

theorem hLength_pos (i : Fin 2) : 0 < hLength i := by
  fin_cases i <;> simp [hLength,alpha_pos]

theorem hLength_ge_one (i : Fin 2) : 1 ≤ hLength i := by
  fin_cases i <;> simp [hLength,one_lt_alpha.le]

theorem hLength_lt_three (i : Fin 2) : hLength i < 3 := by
  fin_cases i <;> simp [hLength]
  linarith [alpha_lt_five_halves]

theorem v_digit_shear {j : Fin 2} {e : Fin 2 × (ℝ × ℤ)}
    (he : e ∈ vDigits j) : 0 ≤ (e.2.2 : ℝ) ∧ (e.2.2 : ℝ) ≤ 1 := by
  fin_cases j <;> simp [vDigits] at he
  · rcases he with rfl | rfl <;> norm_num
  · subst e; norm_num

theorem VPath.shear_bounds {m j : Fin 2} {n : ℕ} {y h : ℝ}
    (p : VPath m n j y h) : 0 ≤ h ∧ h ≤ alpha^n-1 := by
  induction p with
  | root => norm_num
  | @next n j y h e p he ih =>
    obtain ⟨hc,hc'⟩ := v_digit_shear he
    constructor
    · exact add_nonneg (mul_nonneg alpha_pos.le ih.1) hc
    · rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih.2 alpha_pos.le,two_lt_alpha]

theorem VPath.finite (m : Fin 2) (n : ℕ) :
    {t : Fin 2 × (ℝ × ℝ) | VPath m n t.1 t.2.1 t.2.2}.Finite := by
  induction n with
  | zero =>
    apply (finite_singleton (m,((0:ℝ),0))).subset
    rintro ⟨j,y,h⟩ (p : VPath m 0 j y h)
    cases p
    rfl
  | succ n ih =>
    refine (ih.biUnion (fun t _ => (vDigits t.1).finite_toSet.image
      (fun e => (e.1,(beta*t.2.1+e.2.1,alpha*t.2.2+(e.2.2:ℝ)))))).subset ?_
    rintro ⟨j,y,h⟩ (p : VPath m (n+1) j y h)
    cases p with
    | @next _ j y h e p he =>
      exact mem_iUnion₂.mpr ⟨(j,(y,h)),p,⟨e,he,rfl⟩⟩

def band (i : Fin 2) (n : ℕ) (j : Fin 2) (y h : ℝ) : Set P :=
  {p | y ≤ beta^n*p.im ∧ beta^n*p.im ≤ y+vLength j ∧
    h ≤ alpha^n*p.re ∧ alpha^n*p.re ≤ h+2*hLength i*alpha^n+1}

def stage (i : Label) (n : ℕ) : Set P :=
  {p | ∃ j y h, VPath i.2 n j y h ∧ p ∈ band i.1 n j y h}

def K (i : Label) : Set P := {p | ∀ n : ℕ, p ∈ stage i n}

theorem band_closed (i j : Fin 2) (n : ℕ) (y h : ℝ) :
    IsClosed (band i n j y h) := by
  unfold band
  simp only [ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop

theorem stage_closed (i : Label) (n : ℕ) : IsClosed (stage i n) := by
  have he : stage i n = ⋃ (t : Fin 2 × (ℝ × ℝ))
      (_ : VPath i.2 n t.1 t.2.1 t.2.2), band i.1 n t.1 t.2.1 t.2.2 := by
    ext p
    simp only [stage,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨j,y,h,hp,hb⟩
      exact ⟨(j,(y,h)),hp,hb⟩
    · rintro ⟨⟨j,y,h⟩,hp,hb⟩
      exact ⟨j,y,h,hp,hb⟩
  rw [he]
  exact (VPath.finite i.2 n).isClosed_biUnion fun t _ => band_closed _ _ _ _ _

theorem K_closed (i : Label) : IsClosed (K i) := by
  rw [show K i = ⋂ n : ℕ, stage i n by ext; simp [K]]
  exact isClosed_iInter (stage_closed i)

theorem K_bounds {i : Label} {p : P} (hp : p ∈ K i) :
    (0 ≤ p.re ∧ p.re ≤ 2*hLength i.1+1) ∧
    (0 ≤ p.im ∧ p.im ≤ vLength i.2) := by
  obtain ⟨j,y,h,hv,hb⟩ := hp 0
  cases hv
  simpa [band,and_assoc,and_left_comm,and_comm] using hb

theorem K_compact (i : Label) : IsCompact (K i) := by
  apply (isCompact_closedBall (0:P) 10).of_isClosed_subset (K_closed i)
  intro p hp
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := K_bounds hp
  have hv : vLength i.2 < 2 := by
    rcases i with ⟨a,j⟩
    fin_cases j <;> simp [vLength,beta_lt_two]
  have hr : |p.re|+|p.im| ≤ 10 := by
    rw [abs_of_nonneg hx,abs_of_nonneg hy]
    linarith [hLength_lt_three i.1]
  simpa [Metric.mem_closedBall,dist_zero_right] using
    (Complex.norm_le_abs_re_add_abs_im p).trans hr

theorem stage_anti (i : Label) (n : ℕ) : stage i (n+1) ⊆ stage i n := by
  rintro p ⟨j,y,h,hv,hb⟩
  cases hv with
  | @next _ k y h e hv he =>
    obtain ⟨hc,hc'⟩ := v_digit_shear he
    obtain ⟨hd,hd'⟩ := v_digit_bounds he
    refine ⟨k,y,h,hv,?_⟩
    simp only [band,mem_ofPred_eq,pow_succ] at hb ⊢
    rcases hb with ⟨ha,hb,hc₀,hd₀⟩
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith [beta_pos]
    · nlinarith [beta_pos]
    · nlinarith [alpha_pos]
    · have hbig : (0:ℝ) < alpha^n := pow_pos alpha_pos _
      nlinarith [alpha_pos,two_lt_alpha]

theorem stage_antitone (i : Label) : Antitone (stage i) :=
  antitone_nat_of_succ_le (stage_anti i)

theorem v_digit_cover (j : Fin 2) (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ beta*vLength j) :
    ∃ e ∈ vDigits j, e.2.1 ≤ t ∧ t ≤ e.2.1+vLength e.1 := by
  fin_cases j
  · by_cases hb : t ≤ beta
    · exact ⟨(0,(0,0)),by simp [vDigits],by simpa [vLength] using And.intro ht hb⟩
    · refine ⟨(1,(beta,0)),by simp [vDigits],?_⟩
      norm_num [vLength] at *
      constructor
      · linarith
      · nlinarith [beta_sq]
  · refine ⟨(0,(0,1)),by simp [vDigits],?_⟩
    simpa [vLength] using And.intro ht ht'

theorem VPath.cover (m : Fin 2) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ beta^n*vLength m) :
    ∃ j y h, VPath m n j y h ∧ y ≤ t ∧ t ≤ y+vLength j := by
  induction n generalizing t with
  | zero => exact ⟨m,0,0,.root,by simpa using ht,by simpa using ht'⟩
  | succ n ih =>
    have hu : 0 ≤ t/beta := div_nonneg ht beta_pos.le
    have hv : t/beta ≤ beta^n*vLength m := by
      apply (div_le_iff₀ beta_pos).2
      simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using ht'
    obtain ⟨j,y,h,p,hy,hy'⟩ := ih (t/beta) hu hv
    have hx : 0 ≤ t-beta*y := by
      have hh := (le_div_iff₀ beta_pos).1 hy
      nlinarith
    have hx' : t-beta*y ≤ beta*vLength j := by
      have hh := (div_le_iff₀ beta_pos).1 hy'
      nlinarith
    obtain ⟨e,he,he0,he1⟩ := v_digit_cover j (t-beta*y) hx hx'
    exact ⟨e.1,beta*y+e.2.1,alpha*h+(e.2.2:ℝ),p.next he,
      by linarith,by linarith⟩

theorem K_core {i : Label} {p : P}
    (hx : 1 ≤ p.re) (hx' : p.re ≤ 2*hLength i.1)
    (hy : 0 ≤ p.im) (hy' : p.im ≤ vLength i.2) : p ∈ K i := by
  intro n
  have ha : 0 < alpha^n := pow_pos alpha_pos _
  have hb : 0 < beta^n := pow_pos beta_pos _
  obtain ⟨j,y,h,hv,h0,h1⟩ := VPath.cover i.2 n (beta^n*p.im)
    (mul_nonneg hb.le hy) (mul_le_mul_of_nonneg_left hy' hb.le)
  obtain ⟨hh,hh'⟩ := hv.shear_bounds
  refine ⟨j,y,h,hv,h0,h1,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx ha.le]
  · nlinarith [mul_le_mul_of_nonneg_left hx' ha.le]

theorem K_interior_core {i : Label} {p : P}
    (hx : 1 < p.re) (hx' : p.re < 2*hLength i.1)
    (hy : 0 < p.im) (hy' : p.im < vLength i.2) : p ∈ interior (K i) := by
  let U : Set P := {q | 1 < q.re ∧ q.re < 2*hLength i.1 ∧
    0 < q.im ∧ q.im < vLength i.2}
  have ho : IsOpen U := by
    dsimp [U]
    simp only [ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
  have hs : U ⊆ K i := by
    rintro q ⟨h1,h2,h3,h4⟩
    exact K_core h1.le h2.le h3.le h4.le
  exact interior_maximal hs ho ⟨hx,hx',hy,hy'⟩

theorem K_common_interior (i : Label) : point (3/2) (1/2) ∈ interior (K i) := by
  apply K_interior_core <;> simp only [point_re,point_im]
  · norm_num
  · linarith [hLength_ge_one i.1]
  · norm_num
  · rcases i with ⟨a,j⟩
    fin_cases j
    · change (1/2:ℝ) < beta
      linarith [one_lt_beta]
    · norm_num [vLength]

theorem K_inside (i : Label) : (interior (K i)).Nonempty :=
  ⟨_,K_common_interior i⟩

#print axioms K_compact
#print axioms stage_antitone
#print axioms K_inside
end Aperiodic76.Concrete
