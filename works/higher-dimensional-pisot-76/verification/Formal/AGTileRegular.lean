import AGTileEquation
import Mathlib.Analysis.SpecificLimits.Basic

/-! The concrete finite-band supports are regular closed. The proof pulls
actual interior points back along the exact actual subdivision equation. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

theorem K_coordinates {i : Label} {p : P} (hp : p ∈ K i) :
    (0 ≤ p.re ∧ p.re ≤ 6) ∧ (0 ≤ p.im ∧ p.im ≤ 2) := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := K_bounds hp
  have hl : hLength i.1 ≤ 5/2 := by
    rcases i with ⟨a,j⟩
    fin_cases a
    · change alpha ≤ 5/2
      exact alpha_lt_five_halves.le
    · norm_num [hLength]
  have hv : vLength i.2 ≤ 2 := by
    rcases i with ⟨a,j⟩
    fin_cases j
    · change beta ≤ 2
      exact beta_lt_two.le
    · norm_num [vLength]
  exact ⟨⟨hx,by linarith⟩,hy,hy'.trans hv⟩

theorem K_norm_bound {i : Label} {p : P} (hp : p ∈ K i) : ‖p‖ ≤ 10 := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := K_coordinates hp
  apply (Complex.norm_le_abs_re_add_abs_im p).trans
  rw [abs_of_nonneg hx,abs_of_nonneg hy]
  linarith

theorem expansion_norm_lower (z : P) : beta*‖z‖ ≤ ‖expansion z‖ := by
  have hαβ : beta ≤ alpha := by linarith [beta_lt_two,two_lt_alpha]
  have hz : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply,pow_two]
  have hw : ‖expansion z‖^2 = (alpha*z.re)^2+(beta*z.im)^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply,pow_two]
  have hp : 0 ≤ alpha^2-beta^2 := by nlinarith [alpha_pos,beta_pos]
  have hmul := mul_nonneg hp (sq_nonneg z.re)
  have hn : 0 ≤ ‖expansion z‖ := norm_nonneg _
  have hn' : 0 ≤ ‖z‖ := norm_nonneg _
  nlinarith [mul_nonneg beta_pos.le hn']

theorem K_preimage_interior {i : Label} {p : P} {e : Tile}
    (he : e ∈ digits i) (hp : expansion p-e.2 ∈ interior (K e.1)) :
    p ∈ interior (K i) := by
  let f : P → P := fun x => expansion x-e.2
  have hc : Continuous f := expansion.continuous.sub continuous_const
  have hs : f ⁻¹' interior (K e.1) ⊆ K i :=
    fun q hq => (K_equation i q).mpr ⟨e,he,interior_subset hq⟩
  exact interior_maximal hs (isOpen_interior.preimage hc) hp

private theorem K_approx (n : ℕ) {i : Label} {p : P} (hp : p ∈ K i) :
    ∃ q ∈ interior (K i), beta^n*dist p q ≤ 20 := by
  induction n generalizing i p with
  | zero =>
    let q : P := point (3/2) (1/2)
    have hq : q ∈ interior (K i) := K_common_interior i
    refine ⟨q,hq,?_⟩
    simp only [pow_zero,one_mul]
    exact (dist_le_norm_add_norm _ _).trans
      (by linarith [K_norm_bound hp,K_norm_bound (interior_subset hq)])
  | succ n ih =>
    obtain ⟨e,he,hp'⟩ := (K_equation i p).mp hp
    obtain ⟨q,hq,hnear⟩ := ih hp'
    let z : P := expansion.symm (q+e.2)
    have hz : expansion z-e.2 = q := by
      simp [z]
    have hlower : beta*dist p z ≤ dist (expansion p-e.2) q := by
      rw [← hz,dist_sub_right]
      simpa only [dist_eq_norm,map_sub] using expansion_norm_lower (p-z)
    refine ⟨z,K_preimage_interior he (by rw [hz]; exact hq),?_⟩
    have hn : 0 ≤ beta^n := (pow_pos beta_pos n).le
    calc
      beta^(n+1)*dist p z = beta^n*(beta*dist p z) := by rw [pow_succ]; ring
      _ ≤ beta^n*dist (expansion p-e.2) q := mul_le_mul_of_nonneg_left hlower hn
      _ ≤ 20 := hnear

theorem K_regular (i : Label) : closure (interior (K i)) = K i := by
  refine Subset.antisymm (closure_minimal interior_subset (K_closed i)) ?_
  intro p hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (20/ε) one_lt_beta
  have he : 20 < beta^n*ε := (div_lt_iff₀ hε).mp hn
  obtain ⟨q,hq,hnear⟩ := K_approx n hp
  exact ⟨q,hq,lt_of_mul_lt_mul_left (hnear.trans_lt he) (pow_pos beta_pos n).le⟩

#print axioms K_regular
end Aperiodic76.Concrete
