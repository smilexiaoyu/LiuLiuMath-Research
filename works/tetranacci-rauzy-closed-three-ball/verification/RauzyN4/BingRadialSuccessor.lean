import RauzyN4.BingFoldedSeparator
import DifferentialGeometry.Topology.PiecewiseLinear.RadialBandPush
import Mathlib.Topology.TietzeExtension

/-! A whole-sphere transition certified by intersections with old-chart rays.
The admissible thickness is paid before the next closed target is supplied. -/
noncomputable section
open Set Metric Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingRadialSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev A := sphere (0 : E) 1
abbrev S2 := ↥A

/-- Both tests concern the target set in the already fixed chart. -/
structure RayTest (F : E ≃ₜ E) (T : Set E) (d : ℝ) : Prop where
  band : ∀ x ∈ T, ‖F.symm x‖ ∈ Icc (1-d) (1+d)
  single : ∀ q : S2, ∃! r : ℝ, r ∈ Icc (1-d) (1+d) ∧ F (r • (q:E)) ∈ T

/-- Compactness makes the unique ray hits a continuous radius function.
No parametrization of the candidate target is supplied. -/
theorem exists_continuous_radius {F : E ≃ₜ E} {T : Set E} {d : ℝ}
    (hc : IsClosed T) (h : RayTest F T d) (hd : 0 < d) :
    ∃ Q : C(E,ℝ), (∀ x, Q x ∈ Icc (1-d) (1+d)) ∧
      ∀ q : S2, F (Q (q:E) • (q:E)) ∈ T := by
  let J := Icc (1-d) (1+d)
  let Z : Set (S2 × ↥J) := (fun z : S2 × ↥J => F ((z.2:ℝ) • (z.1:E))) ⁻¹' T
  have hcont : Continuous (fun z : S2 × ↥J => F ((z.2:ℝ) • (z.1:E))) :=
    F.continuous.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst))
  have hcZ : IsClosed Z := hc.preimage hcont
  let : CompactSpace ↥J := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hcZ.isCompact
  let proj : ↥Z → S2 := fun z => z.val.1
  have hp : Continuous proj := continuous_fst.comp continuous_subtype_val
  have bij : Function.Bijective proj := by
    constructor
    · intro z w hz
      apply Subtype.ext
      apply Prod.ext hz
      apply Subtype.ext
      obtain ⟨r, _, unique⟩ := h.single (proj z)
      have hw : F ((w.val.2:ℝ) • (proj z:E)) ∈ T := by rw [hz]; exact w.property
      exact (unique _ ⟨z.val.2.property,z.property⟩).trans (unique _ ⟨w.val.2.property,hw⟩).symm
    · intro q
      obtain ⟨r,⟨hr,ht⟩,_⟩ := h.single q
      exact ⟨⟨(q,⟨r,hr⟩),ht⟩,rfl⟩
  let eqv : ↥Z ≃ S2 := Equiv.ofBijective proj bij
  let g : ↥Z ≃ₜ S2 := hp.homeoOfEquivCompactToT2 (f := eqv)
  let radius : C(S2,ℝ) :=
    ⟨fun q => ((g.symm q).val.2:ℝ), continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp g.symm.continuous))⟩
  have inJ (q : S2) : radius q ∈ J := (g.symm q).val.2.property
  obtain ⟨Q,hm,he⟩ := radius.exists_restrict_eq_forall_mem_of_closed inJ
    (show J.Nonempty from ⟨1,by constructor <;> linarith⟩) isClosed_sphere
  refine ⟨Q,hm,?_⟩
  intro q
  have hv : Q (q:E) = radius q := congrArg (fun f : C(S2,ℝ) => f q) he
  have hq : (g.symm q).val.1 = q := g.apply_symm_apply q
  have mem := (g.symm q).property
  change F ((radius q) • ((g.symm q).val.1:E)) ∈ T at mem
  rw [hq] at mem
  rwa [hv]

private theorem tent_le_one (a b p r : ℝ) (ha : a < p) (hb : p < b) :
    radialTent a b p r ≤ 1 := by
  apply max_le zero_le_one
  by_cases hr : r ≤ p
  · apply (min_le_left _ _).trans
    apply (div_le_iff₀ (sub_pos.mpr ha)).2
    linarith
  · apply (min_le_right _ _).trans
    apply (div_le_iff₀ (sub_pos.mpr hb)).2
    linarith

private theorem push_displacement {a b d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (Q : E → ℝ) (hd : 0 ≤ d) (hQ : ∀ u, |Q u - 1| ≤ d) (x : E) :
    dist (radialBandPush a b (fun _ => 1) Q x) x ≤ d := by
  rcases le_or_gt ‖x‖ a with hx | hx
  · rw [radialBandPush_of_norm_le (fun _ => ha1) hx,dist_self]
    exact hd
  · let v := Q (radialBandDirection a x) - 1
    let t := radialTent a b 1 ‖x‖
    have hreal : ‖x‖ ≠ 0 := (ha.trans hx).ne'
    have ht : 0 ≤ t := radialTent_nonneg
    have ht' : t ≤ 1 := tent_le_one a b 1 _ ha1 hb
    have eqn : radialBandPush a b (fun _ => 1) Q x - x = (v*t / ‖x‖) • x := by
      rw [radialBandPush,max_eq_left hx.le,add_smul,one_smul]
      abel
    rw [dist_eq_norm,eqn,norm_smul,Real.norm_eq_abs,abs_div,abs_mul,
      abs_of_nonneg ht,abs_of_nonneg (norm_nonneg x),div_mul_cancel₀ _ hreal]
    exact (mul_le_of_le_one_right (abs_nonneg v) ht').trans (hQ _)

/-- The new ambient map itself receives the whole target and both budgets.
All motion is supported in a band of the old chart. -/
theorem exists_prepaid_radial_successor (F : E ≃ₜ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ T : Set E, IsClosed T → RayTest F T d →
      ∃ G : E ≃ₜ E, G '' A = T ∧
        (∀ x, dist (G x) (F x) < ε) ∧ (∀ x, dist (G.symm x) (F.symm x) < ε) ∧
        ∀ x, ‖x‖ ≤ 1-2*d ∨ 1+2*d ≤ ‖x‖ → G x = F x := by
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:E) 3).uniformContinuousOn_of_continuous F.continuous.continuousOn) ε hε
  let d := min (min ε δ) 1 / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have d1 : d ≤ 1/4 := by dsimp [d]; linarith [min_le_right (min ε δ) (1:ℝ)]
  have de : d < ε := by dsimp [d]; linarith [(min_le_left (min ε δ) 1).trans (min_le_left ε δ)]
  have dδ : d < δ := by dsimp [d]; linarith [(min_le_left (min ε δ) 1).trans (min_le_right ε δ)]
  refine ⟨d,hd,by linarith,?_⟩
  intro T hc h
  obtain ⟨Q,hQ,hit⟩ := exists_continuous_radius hc h hd
  let a := 1-2*d
  let b := 1+2*d
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have h1b : 1 < b := by dsimp [b]; linarith
  have hr (x : E) : a < Q x ∧ Q x < b := by
    rcases hQ x with ⟨l,u⟩
    dsimp [a,b]
    constructor <;> linarith
  obtain ⟨σ,_,_,applyσ⟩ := exists_radialBandPush_family (E := E) (b := b)
    (P := fun _ => 1) (Q := fun z => Q z.2) ha continuous_const (Q.continuous.comp continuous_snd)
    (fun _ => ⟨ha1,h1b⟩) (fun z => hr z.2)
  let R := σ 0
  have small (x : E) : dist (R x) x ≤ d := by
    rw [show R x = _ from (applyσ 0 x).1]
    exact push_displacement ha ha1 h1b Q hd.le (fun u => abs_le.mpr
      ⟨by linarith [(hQ u).1],by linarith [(hQ u).2]⟩) x
  have off (x : E) (hx : ‖x‖ ≤ a ∨ b ≤ ‖x‖) : R x = x := by
    rw [show R x = _ from (applyσ 0 x).1]
    rcases hx with hx | hx
    · exact radialBandPush_of_norm_le (fun _ => ha1) hx
    · exact radialBandPush_of_le_norm (fun _ => h1b) hx
  have atUnit (q : S2) : R q = Q q • (q:E) := by
    have hq := mem_sphere_zero_iff_norm.mp q.property
    rw [show R q = _ from (applyσ 0 q).1]
    simp [radialBandPush,radialBandDirection,hq,max_eq_left ha1.le,radialTent,
      (sub_pos.mpr ha1).ne',(sub_pos.mpr h1b).ne']
  refine ⟨R.trans F,?_,?_,?_,fun x hx => congrArg F (off x hx)⟩
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change F (R z) ∈ T
      rw [atUnit ⟨z,hz⟩]
      exact hit ⟨z,hz⟩
    · intro y hy
      let z := F.symm y
      have hn := h.band y hy
      have hz : 0 < ‖z‖ := (show 0 < 1-d by linarith).trans_le hn.1
      let q : S2 := ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz.le),inv_mul_cancel₀ hz.ne'])⟩
      have hcoord : ‖z‖ • (q:E) = z := by
        change ‖z‖ • ‖z‖⁻¹ • z = z
        rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul]
      obtain ⟨r,_,uniq⟩ := h.single q
      have hzy : F (‖z‖ • (q:E)) ∈ T := by rw [hcoord]; simpa [z] using hy
      have hsame : Q q = ‖z‖ := (uniq _ ⟨hQ q,hit q⟩).trans (uniq _ ⟨hn,hzy⟩).symm
      refine ⟨q,q.property,?_⟩
      change F (R q) = y
      rw [atUnit,hsame,hcoord,F.apply_symm_apply]
  · intro x
    by_cases hx : b ≤ ‖x‖
    · change dist (F (R x)) (F x) < ε
      rwa [off x (Or.inr hx),dist_self]
    · have hx3 : x ∈ closedBall (0:E) 3 := mem_closedBall_zero_iff.mpr (by dsimp [b] at hx; linarith)
      have hRx : R x ∈ closedBall (0:E) 3 := by
        apply mem_closedBall_zero_iff.mpr
        have hh := dist_triangle (R x) x 0
        rw [dist_zero_right,dist_zero_right] at hh
        dsimp [b] at hx
        linarith [small x]
      exact hmod (R x) hRx x hx3 ((small x).trans_lt dδ)
  · intro x
    let y := R.symm (F.symm x)
    have hRy : R y = F.symm x := R.apply_symm_apply _
    change dist y (F.symm x) < ε
    calc
      dist y (F.symm x) = dist (R y) y := by rw [hRy,dist_comm]
      _ < ε := (small y).trans_lt de

/-- For an ordered inner terminal, ray coverage supplies the existence
part. The two local geometric checks left here are thinness and uniqueness. -/
theorem test_of_outward_coverage {F : E ≃ₜ E} {T : Set E} {d R : ℝ} (hd : d < 1)
    (hit : ∀ q : S2, ∃ r ∈ Ioo 1 R, F (r • (q:E)) ∈ T)
    (band : ∀ y ∈ T, ‖F.symm y‖ ∈ Icc (1-d) (1+d))
    (unique : ∀ q : S2, ∀ (r : ℝ), 0 < r → ∀ (t : ℝ), 0 < t → F (r • (q:E)) ∈ T →
      F (t • (q:E)) ∈ T → r = t) : RayTest F T d := by
  refine ⟨band,?_⟩
  intro q
  obtain ⟨r,hr,hs⟩ := hit q
  have hpos : 0 < r := zero_lt_one.trans hr.1
  have hradius := band _ hs
  rw [F.symm_apply_apply,norm_smul,Real.norm_of_nonneg hpos.le,
    (mem_sphere_zero_iff_norm.mp q.property),mul_one] at hradius
  exact ⟨r,⟨hradius,hs⟩,fun t ht => unique q t (by linarith [ht.1.1]) r hpos ht.2 hs⟩

open BingFoldedSeparator in
/-- Thinness, degree one and all-label coverage admit the existing folded
separators. Their distinct actual hits defeat this test at every width. -/
theorem folded_fails_ray_test {δ : ℝ} (hd : 0 < δ) (d : ℝ) :
    ¬ RayTest (Homeomorph.refl E) (stage δ) d := by
  intro h
  obtain ⟨r,_,un⟩ := h.single equator
  have hit (p : S2) (he : fold p = equator) : radius δ p = r := by
    have hmem : stageMap δ p ∈ stage δ := mem_range_self p
    have hb := h.band _ hmem
    change ‖stageMap δ p‖ ∈ Icc (1-d) (1+d) at hb
    rw [stage_norm hd] at hb
    apply un _ ⟨hb,?_⟩
    change radius δ p • (equator:E) ∈ stage δ
    rwa [← he]
  have eqn := (hit lower three_hits.1).trans (hit upper three_hits.2.2).symm
  have hh := mul_lt_mul_of_pos_left (heights_distinct.1.trans heights_distinct.2) hd
  dsimp [radius] at eqn
  linarith

end RauzyN4.BingRadialSuccessor
