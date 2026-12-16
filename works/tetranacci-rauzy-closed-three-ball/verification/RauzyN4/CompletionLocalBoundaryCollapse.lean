import RauzyN4.HalfSpaceBoundaryCollapse
import RauzyN4.CompletionLocalInwardPush

/-! Genuine local boundary-collapse production. The plateau is an OPEN
neighborhood of the original boundary point, while every boundary point
is fixed throughout. No retract or homotopy is supplied. -/
noncomputable section
open Set Filter Topology Classical
open scoped ContinuousMap unitInterval
namespace RauzyN4.CompletionLocalBoundaryCollapse
open CompletionGluing CompletionBoundaryCharts CompletionLocalInwardPush
open HalfSpaceBoundaryCollapse HalfSpaceInwardMotion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

structure Patch {M : Type} [TopologicalSpace M] (U N : Set M) where
  region : Set M
  region_open : IsOpen region
  motion : C(unitInterval × M,M)
  start : ∀ x, motion (0,x) = x
  fixes_boundary : ∀ (t : unitInterval) x, x ∉ U → motion (t,x) = x
  fixed_off : ∀ (t : unitInterval) x, x ∉ N → motion (t,x) = x
  stays : ∀ (t : unitInterval) x, x ∈ N → motion (t,x) ∈ N
  collapses : ∀ x, x ∈ region → motion (1,x) ∉ U

theorem local_collapse_exists {X : Type} [TopologicalSpace X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c)
    (N : Set c.Carrier) (hN : IsOpen N)
    (z : c.Carrier) (hz : z ∉ c.core) (hzN : z ∈ N) :
    ∃ P : Patch c.core N, z ∈ P.region := by
  obtain ⟨e0,hze0,hchart0⟩ := bc z hz
  let e := e0.restrOpen N hN
  have hze : z ∈ e.source := ⟨hze0,hzN⟩
  have hesN : e.source ⊆ N := inter_subset_right
  have hchart : ∀ x ∈ e.source, x ∈ c.core ↔ e x ∈ halfInterior :=
    fun x hx => hchart0 x hx.1
  have hcenter : (e z).val 0 = 0 :=
    le_antisymm (le_of_not_gt (fun h => hz ((hchart z hze).mpr h))) (e z).property
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp e.open_target (e z) (e.map_source hze)
  let O : Set c.Carrier := e.source ∩ e ⁻¹' Metric.ball (e z) r
  have hO : IsOpen O := e.isOpen_inter_preimage Metric.isOpen_ball
  have hzO : z ∈ O := ⟨hze,Metric.mem_ball_self hr⟩
  obtain ⟨J,hJ,hzJ,hJO,hJc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hO (singleton_subset_iff.mpr hzO)
  obtain ⟨b,hb1,hbc,hbs,hbr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hJc hO hJO
  let weight (p : unitInterval × c.Carrier) : unitInterval :=
    ⟨(p.1 : ℝ)*b p.2, mul_nonneg p.1.property.1 (hbr _).1,
      (mul_le_mul_of_nonneg_left (hbr _).2 p.1.property.1).trans (by simpa using p.1.property.2)⟩
  have hweight : Continuous weight :=
    ((continuous_subtype_val.comp continuous_fst).mul (b.continuous.comp continuous_snd)).subtype_mk _
  let F (p : unitInterval × c.Carrier) : c.Carrier := e.symm (collapse (weight p) (e p.2))
  have htarget (p : unitInterval × c.Carrier) (hp : p.2 ∈ O) :
      collapse (weight p) (e p.2) ∈ e.target := hball (collapse_mem_ball _ (e z) hcenter hp.2 _)
  have hF : ContinuousOn F (Prod.snd ⁻¹' O) := by
    apply e.continuousOn_symm.comp
    · exact collapse_continuous.continuousOn.comp
        (hweight.continuousOn.prodMk
          (e.continuousOn.comp continuous_snd.continuousOn (fun p hp => hp.1)))
        (fun _ _ => mem_univ _)
    · exact htarget
  have hzero (t : unitInterval) (x : c.Carrier) (hx : x ∈ O) (hb : b x = 0) : F (t,x) = x := by
    have hw : weight (t,x) = 0 := Subtype.ext (by change (t : ℝ)*b x = 0; rw [hb,mul_zero])
    change e.symm (collapse (weight (t,x)) (e x)) = x
    rw [hw,collapse_zero]
    exact e.left_inv hx.1
  let H : C(unitInterval × c.Carrier,c.Carrier) :=
    ⟨fun p => if p.2 ∈ O then F p else p.2,
      by
        apply (continuous_localized_motion O hO b hbs F hF hzero).congr
        intro p
        by_cases hp : p.2 ∈ O <;> simp only [hp,ite_true,ite_false]⟩
  refine ⟨{
    region := J
    region_open := hJ
    motion := H
    start := ?_
    fixes_boundary := ?_
    fixed_off := ?_
    stays := ?_
    collapses := ?_ },hzJ (mem_singleton z)⟩
  · intro x
    by_cases hx : x ∈ O
    · change (if x ∈ O then F (0,x) else x) = x
      rw [if_pos hx]
      change e.symm (collapse (weight (0,x)) (e x)) = x
      have hw : weight (0,x) = 0 := Subtype.ext (zero_mul _)
      rw [hw,collapse_zero]
      exact e.left_inv hx.1
    · exact if_neg hx
  · intro t x hxcore
    by_cases hx : x ∈ O
    · change (if x ∈ O then F (t,x) else x) = x
      rw [if_pos hx]
      change e.symm (collapse (weight (t,x)) (e x)) = x
      rw [collapse_fixed _ _ (fun hh => hxcore ((hchart x hx.1).mpr hh))]
      exact e.left_inv hx.1
    · exact if_neg hx
  · intro t x hxN
    exact if_neg (fun hx : x ∈ O => hxN (hesN hx.1))
  · intro t x hxN
    by_cases hx : x ∈ O
    · change (if x ∈ O then F (t,x) else x) ∈ N
      rw [if_pos hx]
      exact hesN (e.map_target (htarget (t,x) hx))
    · simpa only [H,ContinuousMap.coe_mk,if_neg hx] using hxN
  · intro x hx
    have hxO : x ∈ O := hJO (subset_closure hx)
    have hb : b x = 1 := hb1 (subset_closure hx)
    have hw : weight (1,x) = 1 := Subtype.ext (by change (1 : ℝ)*b x = 1; rw [hb,one_mul])
    intro hcore
    have hc : e (H (1,x)) ∈ halfInterior :=
      (hchart _ (by
        change (if x ∈ O then F (1,x) else x) ∈ e.source
        rw [if_pos hxO]
        exact e.map_target (htarget (1,x) hxO))).mp hcore
    change e (if x ∈ O then F (1,x) else x) ∈ halfInterior at hc
    rw [if_pos hxO] at hc
    change e (e.symm (collapse (weight (1,x)) (e x))) ∈ halfInterior at hc
    rw [e.right_inv (htarget (1,x) hxO),hw,collapse_one] at hc
    exact (lt_irrefl (0 : ℝ)) hc

end RauzyN4.CompletionLocalBoundaryCollapse
