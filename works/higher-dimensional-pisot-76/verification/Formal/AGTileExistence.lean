import AGTileEquation
import APathWitness

/-! Construction of a genuine legal whole-plane tiling by nested supertiles.
No pre-existing hull point is assumed. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

private theorem alpha_cube_eq : alpha^3=5*alpha+2 := by
  calc alpha^3=alpha*alpha^2 := by ring
       _=5*alpha+2 := by rw [alpha_sq]; nlinarith [alpha_sq]
private theorem beta_cube_eq : beta^3=2*beta+1 := by
  calc beta^3=beta*beta^2 := by ring
       _=2*beta+1 := by rw [beta_sq]; nlinarith [beta_sq]

def seedPoint : P := point ((6*alpha+3)/(5*alpha+1)) (beta/2)

theorem seedPoint_interior : seedPoint ∈ interior (K AC) := by
  have hd : 0 < 5*alpha+1 := by linarith [alpha_pos]
  apply K_interior_core <;> simp only [seedPoint,point_re,point_im]
  · apply (lt_div_iff₀ hd).2
    linarith [alpha_pos]
  · have hx : (6*alpha+3)/(5*alpha+1) < 2 := by
      apply (div_lt_iff₀ hd).2
      linarith [two_lt_alpha]
    norm_num [hLength]
    linarith [two_lt_alpha]
  · linarith [beta_pos]
  · norm_num [vLength]
    linarith [beta_pos]

theorem seedPoint_fixed :
    inflate (rule K) 3 seedPoint-seedPoint=point (6*alpha+3) (beta^2) := by
  have hd : 5*alpha+1 ≠ 0 := by linarith [alpha_pos]
  apply Complex.ext
  · simp only [Complex.sub_re,inflate_re,seedPoint,point_re,alpha_cube_eq]
    field_simp
    ring
  · simp only [Complex.sub_im,inflate_im,seedPoint,point_im,beta_cube_eq]
    ring

private theorem pow_three_growth (rho : ℝ) (hr : 0 ≤ rho) (h3 : 2 ≤ rho^3) (n : ℕ) :
    (n:ℝ)+1 ≤ rho^(3*n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.mul_add,Nat.mul_one,pow_add]
    have hp : 0 ≤ rho^(3*n) := pow_nonneg hr _
    have hh := mul_le_mul_of_nonneg_left h3 hp
    push_cast
    nlinarith

private theorem alpha_growth (n : ℕ) : (n:ℝ)+1 ≤ alpha^(3*n) :=
  pow_three_growth alpha alpha_pos.le (by rw [alpha_cube_eq]; linarith [alpha_pos]) n
private theorem beta_growth (n : ℕ) : (n:ℝ)+1 ≤ beta^(3*n) :=
  pow_three_growth beta beta_pos.le (by rw [beta_cube_eq]; linarith [one_lt_beta]) n

/-- Every point of the physical plane eventually belongs to the inflated seed. -/
theorem seed_exhausts (x : P) :
    ∃ n : ℕ, ∃ y ∈ K AC,
      inflate (rule K) (3*n) y = inflate (rule K) (3*n) seedPoint+x := by
  obtain ⟨epsilon,hepsilon,hball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior seedPoint seedPoint_interior
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(|x.re|+|x.im|)/epsilon)
  have hn' : 2*(|x.re|+|x.im|) < (n:ℝ)*epsilon :=
    (div_lt_iff₀ hepsilon).1 hn
  have ha : 0 < alpha^(3*n) := pow_pos alpha_pos _
  have hb : 0 < beta^(3*n) := pow_pos beta_pos _
  let z : P := point (x.re/alpha^(3*n)) (x.im/beta^(3*n))
  have hx : |z.re| < epsilon/2 := by
    simp only [z,point_re,abs_div,abs_of_pos ha]
    apply (div_lt_iff₀ ha).2
    have hg := mul_le_mul_of_nonneg_right (alpha_growth n) hepsilon.le
    nlinarith [abs_nonneg x.re,abs_nonneg x.im]
  have hy : |z.im| < epsilon/2 := by
    simp only [z,point_im,abs_div,abs_of_pos hb]
    apply (div_lt_iff₀ hb).2
    have hg := mul_le_mul_of_nonneg_right (beta_growth n) hepsilon.le
    nlinarith [abs_nonneg x.re,abs_nonneg x.im]
  have hz : ‖z‖ < epsilon :=
    (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith)
  have hyK : seedPoint+z ∈ K AC := by
    apply interior_subset
    apply hball
    simpa [Metric.mem_ball,dist_eq_norm] using hz
  refine ⟨n,seedPoint+z,hyK,?_⟩
  rw [inflate_add]
  congr 1
  apply Complex.ext <;> simp only [inflate_re,inflate_im,z,point_re,point_im] <;>
    field_simp [ha.ne',hb.ne']

private theorem K_descendant (n : ℕ) {m : Label} {x : P} (hx : x ∈ K m) :
    ∃ i u, Path (rule K) m n i u ∧ inflate (rule K) n x-u ∈ K i := by
  induction n with
  | zero => exact ⟨m,0,.root,by simpa using hx⟩
  | succ n ih =>
    obtain ⟨i,u,hu,hy⟩ := ih
    obtain ⟨e,he,hz⟩ := (K_equation i _).mp hy
    exact ⟨e.1,_,hu.next he,by
      rw [inflate_succ,child,←sub_sub,←map_sub]
      exact hz⟩

private theorem K_intPull {i : Label} {d : Tile} (hd : d ∈ digits i) {x : P}
    (hx : expansion x-d.2 ∈ interior (K d.1)) : x ∈ interior (K i) :=
  interior_maximal (t := (fun y => expansion y-d.2) ⁻¹' interior (K d.1))
    (fun y hy => (K_equation i y).mpr ⟨d,hd,interior_subset hy⟩)
    (isOpen_interior.preimage (expansion.continuous.sub continuous_const)) hx

/-- Fixed-seed stage, with its actual physical anchor shift. -/
def seedStage (n : ℕ) : Patch :=
  {d | Path (rule K) AC (3*n) d.1 (d.2+inflate (rule K) (3*n) seedPoint)}

def seedTiling : Patch := {d | ∃ n : ℕ, d ∈ seedStage n}

theorem seedStage_mono_step (n : ℕ) : seedStage n ⊆ seedStage (n+1) := by
  intro d hd
  have h := (interior_child K).append hd
  have he : 3+3*n=3*(n+1) := by omega
  rw [he] at h
  have hx : inflate (rule K) (3*n) (point (6*alpha+3) (beta^2))+
      (d.2+inflate (rule K) (3*n) seedPoint) =
      d.2+inflate (rule K) (3*(n+1)) seedPoint := by
    rw [←seedPoint_fixed,inflate_sub,inflate_comp]
    rw [he]
    abel
  rw [hx] at h
  exact h

theorem seedStage_monotone : Monotone seedStage :=
  monotone_nat_of_le_succ seedStage_mono_step

theorem seedTiling_cover (x : P) : ∃ d ∈ seedTiling, x-d.2 ∈ K d.1 := by
  obtain ⟨n,y,hy,hy'⟩ := seed_exhausts x
  obtain ⟨i,u,hp,hk⟩ := K_descendant (3*n) hy
  refine ⟨(i,u-inflate (rule K) (3*n) seedPoint),⟨n,?_⟩,?_⟩
  · simpa [seedStage] using hp
  · rw [hy'] at hk
    simpa [sub_sub_eq_add_sub,add_comm] using hk

theorem seedTiling_language (F : Patch) (hF : F.Finite) (hsub : F ⊆ seedTiling) :
    Occurs (rule K) F := by
  classical
  let E := {d : Tile // d ∈ F}
  haveI : Fintype E := hF.fintype
  choose f hf using (fun d : E => hsub d.2)
  let N : ℕ := Finset.univ.sup f
  refine ⟨AC,3*N,-inflate (rule K) (3*N) seedPoint,?_⟩
  intro d hd
  have hle : f ⟨d,hd⟩ ≤ N := Finset.le_sup (Finset.mem_univ _)
  have hh := seedStage_monotone hle (hf ⟨d,hd⟩)
  simpa [seedStage] using hh

section Separation
variable (hD : ∀ i, ∀ d ∈ digits i, ∀ e ∈ digits i, ∀ x : P,
  x-d.2 ∈ interior (K d.1) → x-e.2 ∈ interior (K e.1) → d=e)
include hD

private theorem K_levels {m i j : Label} {n : ℕ} {u v x : P}
    (p : Path (rule K) m n i u) (q : Path (rule K) m n j v)
    (hx : x-u ∈ interior (K i)) (hy : x-v ∈ interior (K j)) : i=j ∧ u=v := by
  induction p generalizing j v x with
  | root => cases q; exact ⟨rfl,rfl⟩
  | @next n i u d hu hd ih =>
    cases q with
    | @next _ j v e hv he =>
      let y := expansion.symm x
      have eq : expansion y=x := expansion.apply_symm_apply _
      have dec (a : P) (c : Tile) :
          x-child (rule K) a c=expansion (y-a)-c.2 := by
        rw [child,rule_A,map_sub,eq,sub_sub]
      rw [dec] at hx hy
      obtain ⟨rfl,rfl⟩ := ih hv (K_intPull hd hx) (K_intPull he hy)
      have de := hD i d hd e he (expansion (y-u)) hx hy
      subst e
      exact ⟨rfl,rfl⟩

theorem seedTiling_separate :
    ∀ d ∈ seedTiling, ∀ e ∈ seedTiling, ∀ x : P,
      x-d.2 ∈ interior (K d.1) → x-e.2 ∈ interior (K e.1) → d=e := by
  rintro d ⟨n,hd⟩ e ⟨m,he⟩ x hx hy
  let N := max n m
  have hd' := seedStage_monotone (le_max_left n m) hd
  have he' := seedStage_monotone (le_max_right n m) he
  have hs := K_levels hD hd' he' (x:=x+inflate (rule K) (3*N) seedPoint)
    (by simpa [N] using hx) (by simpa [N] using hy)
  apply Prod.ext hs.1
  exact add_right_cancel hs.2

theorem seedTiling_legal_of_disjoint : Legal (rule K) seedTiling where
  cover := seedTiling_cover
  separate := seedTiling_separate hD
  language := seedTiling_language

end Separation
#print axioms seed_exhausts
#print axioms seedStage_monotone
#print axioms seedTiling_legal_of_disjoint
end Aperiodic76.Concrete
