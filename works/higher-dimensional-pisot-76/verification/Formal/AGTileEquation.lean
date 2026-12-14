import AGeometryStages
import AVerticalFirst

/-! Exact subdivision of the actual compact supports, obtained from finite
vertical-address bands. The finite first-edge choice is retained at all depths. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

theorem h_digit_bounds {i : Fin 2} {e : Fin 2 × QR} (he : e ∈ hDigits i) :
    0 ≤ 2*eval alpha e.2 ∧
      2*eval alpha e.2+2*hLength e.1 ≤ 2*alpha*hLength i := by
  fin_cases i
  · simp [hDigits] at he
    rcases he with rfl | rfl | rfl <;> constructor <;>
      norm_num [eval,hLength] <;> nlinarith [alpha_sq,two_lt_alpha]
  · simp [hDigits] at he
    subst e
    simp [eval,hLength,alpha_pos.le]

theorem h_digit_cover (i : Fin 2) (a t : ℝ) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (ht' : t ≤ 2*alpha*hLength i*a+1) :
    ∃ e ∈ hDigits i, 2*eval alpha e.2*a ≤ t ∧
      t ≤ (2*eval alpha e.2+2*hLength e.1)*a+1 := by
  fin_cases i
  · by_cases h1 : t ≤ 2*alpha*a+1
    · refine ⟨(0,(0,0)),by simp [hDigits],?_⟩
      simpa [eval,hLength] using And.intro ht h1
    · by_cases h2 : t ≤ 4*alpha*a+1
      · refine ⟨(0,(0,1)),by simp [hDigits],?_⟩
        norm_num [eval,hLength]
        constructor <;> linarith
      · refine ⟨(1,(0,2)),by simp [hDigits],?_⟩
        norm_num [eval,hLength]
        have heq : 2*alpha*alpha*a=(4*alpha+2)*a := by
          calc 2*alpha*alpha*a=2*(alpha^2)*a := by ring
               _=(4*alpha+2)*a := by rw [alpha_sq]; ring
        norm_num [hLength] at ht'
        constructor <;> nlinarith
  · refine ⟨(0,(0,0)),by simp [hDigits],?_⟩
    simpa [eval,hLength] using And.intro ht ht'

theorem stage_succ_iff (i : Label) (n : ℕ) (p : P) :
    p ∈ stage i (n+1) ↔
      ∃ e ∈ digits i, expansion p-e.2 ∈ stage e.1 n := by
  have ha : 0 < alpha^n := pow_pos alpha_pos _
  have hb : 0 < beta^n := pow_pos beta_pos _
  constructor
  · rintro ⟨j,y,h,hv,hband⟩
    obtain ⟨v,hv0,z,g,hpath,hy,hh⟩ := hv.first
    rcases hband with ⟨hy0,hy1,hx0,hx1⟩
    rw [hy] at hy0 hy1
    rw [hh] at hx0 hx1
    have ht0 : 0 ≤ alpha^(n+1)*p.re-(alpha^n*(v.2.2:ℝ)+g) := by linarith
    have ht1 : alpha^(n+1)*p.re-(alpha^n*(v.2.2:ℝ)+g) ≤
        2*alpha*hLength i.1*alpha^n+1 := by
      rw [pow_succ] at hx1 ⊢
      nlinarith
    obtain ⟨a,ha0,hat0,hat1⟩ := h_digit_cover i.1 (alpha^n)
      (alpha^(n+1)*p.re-(alpha^n*(v.2.2:ℝ)+g)) ha.le ht0 ht1
    refine ⟨digitMap (a,v),mem_digits.mpr ⟨a,ha0,v,hv0,rfl⟩,j,z,g,hpath,?_⟩
    simp only [band,mem_ofPred_eq,digitMap,Complex.sub_re,Complex.sub_im,
      point_re,point_im,expansion_re,expansion_im]
    rw [pow_succ] at hy0 hy1 hat0 hat1
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  · rintro ⟨e,he,j,z,g,hpath,hband⟩
    obtain ⟨a,ha0,v,hv0,rfl⟩ := mem_digits.mp he
    have hp := hpath.prepend hv0
    refine ⟨j,beta^n*v.2.1+z,alpha^n*(v.2.2:ℝ)+g,hp,?_⟩
    obtain ⟨ha1,ha2⟩ := h_digit_bounds ha0
    simp only [band,mem_ofPred_eq,digitMap,Complex.sub_re,Complex.sub_im,
      point_re,point_im,expansion_re,expansion_im] at hband
    simp only [band,mem_ofPred_eq,pow_succ]
    rcases hband with ⟨hy0,hy1,hx0,hx1⟩
    have ha1' := mul_nonneg ha1 ha.le
    have ha2' := mul_le_mul_of_nonneg_right ha2 ha.le
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

/-- No limit-stage branch is discarded: one of finitely many first child
    digits witnesses all stages, hence membership in its actual compact tile. -/
theorem K_equation (i : Label) (p : P) :
    p ∈ K i ↔ ∃ e ∈ digits i, expansion p-e.2 ∈ K e.1 := by
  classical
  constructor
  · intro hp
    by_contra hn
    have hn' : ∀ e ∈ digits i, ∃ n : ℕ,
        expansion p-e.2 ∉ stage e.1 n := by
      intro e he
      by_contra hne
      push_neg at hne
      exact hn ⟨e,he,hne⟩
    let E := {e : Tile // e ∈ digits i}
    haveI : Fintype E := Fintype.ofFinite E
    choose f hf using (fun e : E => hn' e.1 e.2)
    let N : ℕ := Finset.univ.sup f
    obtain ⟨e,he,hs⟩ := (stage_succ_iff i N p).mp (hp (N+1))
    have hle : f ⟨e,he⟩ ≤ N := Finset.le_sup (Finset.mem_univ _)
    exact hf ⟨e,he⟩ (stage_antitone e.1 hle hs)
  · rintro ⟨e,he,hp⟩ n
    cases n with
    | zero =>
      exact stage_anti i 0 ((stage_succ_iff i 0 p).mpr ⟨e,he,hp 0⟩)
    | succ n =>
      exact (stage_succ_iff i n p).mpr ⟨e,he,hp n⟩

#print axioms stage_succ_iff
#print axioms K_equation
end Aperiodic76.Concrete
