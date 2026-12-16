import RauzyN4.PrincipalArcIntersections
import RauzyN4.MacroBounds
import RauzyN4.ReversingZipperInjective

/-! A genuine closed-interval homeomorphism onto the COMPLETE principal
original triple contact. Surjectivity, injectivity and both continuities
are proved; the map is not merely an arc selected inside that contact. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 4000000

theorem macro_power_norm (k : Fin 2) (x : R4) :
    ‖P ((M^[macroPower k]) x)‖ ≤ (9/10 : ℝ)*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs,macro_power_formula]
  calc
    _ ≤ ∑ j : Fin 4,|macroCoeff k i j*x j| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => macroCoeff k i j*x j)
    _ ≤ ∑ j : Fin 4,macroBound k i j*‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul (macro_coeff_bound k i j)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
        (abs_nonneg _) (le_trans (abs_nonneg _) (macro_coeff_bound k i j))
    _=(∑ j : Fin 4,macroBound k i j)*‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (9/10 : ℝ)*‖x‖ := mul_le_mul_of_nonneg_right (macro_row_bound k i) (norm_nonneg _)

theorem M_iterate_sub (n : ℕ) (x y : R4) : (M^[n]) (x-y)=(M^[n]) x-(M^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,M_sub]

def extendedPrincipalMap (k : Fin 3) (x : R4) : R4 :=
  proj (principalTranslations k)+P ((M^[principalDepth k]) x)

theorem extendedPrincipalMap_eq (k : Fin 3) {x : R4} (hx : x ∈ stablePlane) :
    extendedPrincipalMap k x=principalMap k x := by
  change proj (principalTranslations k)+P ((M^[principalDepth k]) x)=
    proj (principalTranslations k)+(H^[principalDepth k]) x
  rw [← H_iterate_P,P_eq_self hx]

theorem extendedPrincipalMap_lipschitz (k : Fin 3) :
    LipschitzWith (9/10 : NNReal) (extendedPrincipalMap k) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hnorm : ‖P ((M^[principalDepth k]) (x-y))‖ ≤ (9/10 : ℝ)*‖x-y‖ := by
    fin_cases k
    · exact macro_power_norm 0 _
    · exact macro_power_norm 1 _
    · exact macro_power_norm 0 _
  have he : extendedPrincipalMap k x-extendedPrincipalMap k y=P ((M^[principalDepth k]) (x-y)) := by
    rw [M_iterate_sub,P_sub]
    unfold extendedPrincipalMap
    abel
  rw [dist_eq_norm,he]
  simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_ofNat] using hnorm

theorem H_iterate_injective_on_plane (n : ℕ) {x y : R4}
    (hx : x ∈ stablePlane) (hy : y ∈ stablePlane) (h : (H^[n]) x=(H^[n]) y) : x=y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
    exact ih (H_injective_on_plane (iterate_mem_plane hx n) (iterate_mem_plane hy n) h)

theorem extendedPrincipalMap_injOn (k : Fin 3) : Set.InjOn (extendedPrincipalMap k) (atlasSet 2) := by
  intro x hx y hy he
  rw [extendedPrincipalMap_eq k (atlasSet_subset_plane _ hx),
    extendedPrincipalMap_eq k (atlasSet_subset_plane _ hy)] at he
  apply H_iterate_injective_on_plane (principalDepth k) (atlasSet_subset_plane _ hx) (atlasSet_subset_plane _ hy)
  exact add_left_cancel he

theorem extendedPrincipalMap_image (k : Fin 3) :
    extendedPrincipalMap k '' atlasSet 2=principalMap k '' atlasSet 2 := by
  apply image_congr
  intro x hx
  exact extendedPrincipalMap_eq k (atlasSet_subset_plane _ hx)

def principalZipper : ReversingZipper.Data where
  maps := extendedPrincipalMap
  ratio := 9/10
  ratio_lt_one := by norm_num
  lipschitz := extendedPrincipalMap_lipschitz
  p := principalP
  q := principalQ
  first := by rw [extendedPrincipalMap_eq _ (atlasSet_subset_plane _ principalP_mem)]; exact principal_first
  seam01 := by
    rw [extendedPrincipalMap_eq _ (atlasSet_subset_plane _ principalQ_mem),
      extendedPrincipalMap_eq _ (atlasSet_subset_plane _ principalQ_mem)]
    exact principal_joinA_left.trans principal_joinA_right.symm
  seam12 := by
    rw [extendedPrincipalMap_eq _ (atlasSet_subset_plane _ principalP_mem),
      extendedPrincipalMap_eq _ (atlasSet_subset_plane _ principalP_mem)]
    exact principal_joinB_left.trans principal_joinB_right.symm
  last := by rw [extendedPrincipalMap_eq _ (atlasSet_subset_plane _ principalQ_mem)]; exact principal_last

def principalChain : ReversingZipper.ChainData principalZipper where
  set := atlasSet 2
  compact := atlasSet_isCompact 2
  nonempty := atlasSet_nonempty 2
  invariant := by
    change atlasSet 2=⋃ k : Fin 3,extendedPrincipalMap k '' atlasSet 2
    simp only [extendedPrincipalMap_image]
    exact principal_macro_equation
  injective := extendedPrincipalMap_injOn
  distinct := principalP_ne_Q
  meet01 := by
    change (extendedPrincipalMap 0 '' atlasSet 2) ∩ (extendedPrincipalMap 1 '' atlasSet 2)=
      {extendedPrincipalMap 0 principalQ}
    rw [extendedPrincipalMap_image,extendedPrincipalMap_image,
      extendedPrincipalMap_eq _ (atlasSet_subset_plane _ principalQ_mem),principal_joinA_left]
    exact principal_exact_intersections.1
  meet12 := by
    change (extendedPrincipalMap 1 '' atlasSet 2) ∩ (extendedPrincipalMap 2 '' atlasSet 2)=
      {extendedPrincipalMap 1 principalP}
    rw [extendedPrincipalMap_image,extendedPrincipalMap_image,
      extendedPrincipalMap_eq _ (atlasSet_subset_plane _ principalP_mem),principal_joinB_left]
    exact principal_exact_intersections.2.1
  disjoint02 := by
    change Disjoint (extendedPrincipalMap 0 '' atlasSet 2) (extendedPrincipalMap 2 '' atlasSet 2)
    rw [extendedPrincipalMap_image,extendedPrincipalMap_image]
    exact principal_exact_intersections.2.2

/-- A constructed interval homeomorphism onto the COMPLETE original contact. -/
def principalArcHomeomorph : ReversingZipper.Interval ≃ₜ atlasSet 2 := principalChain.homeomorph

theorem principalArc_left : (principalArcHomeomorph ReversingZipper.leftEnd : R4)=principalP :=
  principalChain.homeomorph_left

theorem principalArc_right : (principalArcHomeomorph ReversingZipper.rightEnd : R4)=principalQ :=
  principalChain.homeomorph_right

end RauzyN4
