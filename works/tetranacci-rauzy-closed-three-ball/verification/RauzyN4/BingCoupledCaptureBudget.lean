import RauzyN4.BingPairedOpenPocket
import RauzyN4.BingPrescribedCoreBudget
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCoupledCaptureBudget
open BingOriginalSphereRetraction BingActualPairedStage BingPrescribedCoreBudget
open BingGreedyChartChain (chart_solid)
open BingStableChartCorrection BingPairedOpenPocket BingRenewableFace
open BingOriginalDenseMarks (sphereParameter)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Each target must be payable at the same standard closed-ball coordinate
for both bills. Independent closest-point tests discard this coupling. -/
def coupledTube {a : E} (s : Stage {a} univ) (α β : ℝ) : Set E :=
  euclideanInside ∩ {y | ∃ z ∈ closedBall (0:E) 1,
    dist y (s.chart z) ≤ α ∧ dist (s.chart.symm y) z ≤ β}

theorem capture_in_coupled_component {a : E} {s t : Stage {a} univ} {α β : ℝ}
    (hf : ∀ x, dist (t.chart x) (s.chart x) ≤ α)
    (hi : ∀ y, dist (t.chart.symm y) (s.chart.symm y) ≤ β) :
    t.carrier ⊆ connectedComponentIn (coupledTube s α β) a := by
  have hsub : t.carrier ⊆ coupledTube s α β := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (chart_solid t).symm.subset hy
    have h := hi (t.chart z)
    rw [t.chart.symm_apply_apply,dist_comm] at h
    exact ⟨t.inside hy,z,hz,hf z,h⟩
  have hconn : IsPreconnected t.carrier := (chart_solid t).symm ▸
    (convex_closedBall (0:E) 1).isPreconnected.image t.chart t.chart.continuous.continuousOn
  exact hconn.subset_connectedComponentIn (interior_subset (t.core (mem_singleton a))) hsub

private def annulus (β : ℝ) : Set E := {z | 1 < ‖z‖ ∧ ‖z‖ < 1+β/2}

private theorem annulus_open (β : ℝ) : IsOpen (annulus β) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Positive radial ranges over the original standard sphere are preconnected. -/
theorem radial_band_preconnected {I : Set ℝ} (hI : IsPreconnected I) (hp : ∀ r ∈ I, 0 < r) :
    IsPreconnected {z : E | ‖z‖ ∈ I} := by
  let scale : ℝ × E → E := fun u => u.1 • u.2
  have hc : Continuous scale := continuous_fst.smul continuous_snd
  have hS : IsPreconnected (sphere (0:E) 1) := isPreconnected_iff_preconnectedSpace.mpr
    (inferInstance : PreconnectedSpace S2)
  have he : scale '' (I ×ˢ sphere (0:E) 1) = {z : E | ‖z‖ ∈ I} := by
    ext x
    constructor
    · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,rfl⟩
      have hn := mem_sphere_zero_iff_norm.mp hy
      change ‖r • y‖ ∈ I
      rwa [norm_smul,Real.norm_of_nonneg (hp r hr).le,hn,mul_one]
    · intro hx
      have hpos : 0 < ‖x‖ := hp _ hx
      let y := ‖x‖⁻¹ • x
      have hy : ‖y‖ = 1 := by
        dsimp [y]
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hpos).le,inv_mul_cancel₀ hpos.ne']
      refine ⟨⟨‖x‖,y⟩,⟨hx,mem_sphere_zero_iff_norm.mpr hy⟩,?_⟩
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
  rw [← he]
  exact (hI.prod hS).image scale hc.continuousOn

private theorem annulus_connected (β : ℝ) : IsPreconnected (annulus β) :=
  radial_band_preconnected (I := Ioo 1 (1+β/2)) isPreconnected_Ioo (fun _ h => one_pos.trans h.1)

/-- On the true n4 side there is a chart of an actual PL seed and an unhit
basis member wholly inside the old anchored component. Despite both old
distance tests, every point of that basis member fails the common-coordinate
test with slack. Even arbitrary ambient charts with the two specified global
budgets cannot hit the target with their closed ball. -/
theorem old_component_does_not_pay_a_basis_hit {a : E} (f : FaceStage a)
    {𝓑 : Set (Set E)} (h𝓑 : IsTopologicalBasis 𝓑) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Stage {a} univ) (α β : ℝ) (O : Set E),
      s.carrier = f.s.carrier ∧ EqOn s.chart f.s.chart (closedBall (0:E) 1) ∧
      α ∈ Ioo 0 ε ∧ β ∈ Ioo 0 ε ∧
      O ∈ 𝓑 ∧ O.Nonempty ∧ O ⊆ connectedComponentIn (captureTube s α β) a ∧ Disjoint O s.carrier ∧
      (∀ y ∈ O, ∀ z ∈ closedBall (0:E) 1, dist (s.chart.symm y) z ≤ β → α < dist y (s.chart z)) ∧
      ∀ H : E ≃ₜ E, (∀ z, dist (H z) (s.chart z) ≤ α) →
        (∀ y, dist (H.symm y) (s.chart.symm y) ≤ β) → Disjoint O (H '' closedBall (0:E) 1) := by
  let D := f.s.carrier
  let G := f.s.chart
  let u := (sphereParameter f.i).val
  let x := G u
  let p := -u
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereParameter f.i).property
  have hp : ‖p‖ = 1 := (norm_neg u).trans hu
  have hne : p ≠ u := by
    intro h
    have hd : u + u = 0 := add_eq_zero_iff_eq_neg.mpr h.symm
    rw [← two_smul ℝ] at hd
    have hu₀ := (smul_eq_zero.mp hd).resolve_left (by norm_num)
    rw [hu₀,norm_zero] at hu
    exact zero_ne_one hu
  let α := min (dist x (G p)/8) (ε/2)
  have hl : 0 < dist x (G p) := dist_pos.mpr (fun h => hne (G.injective h.symm))
  have hα : 0 < α := lt_min (by positivity) (half_pos hε)
  have hαε : α < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hαl : α ≤ dist x (G p)/8 := min_le_left _ _
  obtain ⟨δ,hδ,close⟩ := Metric.continuousAt_iff.mp G.continuous.continuousAt α hα
  let β := min (δ/4) (ε/2)
  have hβ : 0 < β := lt_min (by positivity) (half_pos hε)
  have hβδ : β ≤ δ/4 := min_le_left _ _
  have hβε : β < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hxfr : x ∈ frontier D := f.s.boundary.subset (mem_image_of_mem G (sphereParameter f.i).property)
  have hxD : x ∈ D := f.s.pl.isPolyhedron.isClosed.frontier_subset hxfr
  have hxU : x ∈ euclideanInside := f.s.inside hxD
  have hxN : f.V ∩ euclideanInside ∩ ball x α ∈ 𝓝 x :=
    inter_mem ((f.openV.inter euclideanInside_isOpen).mem_nhds ⟨f.memV,hxU⟩) (ball_mem_nhds _ hα)
  obtain ⟨r,hr,sub,_,_,_,hinv⟩ := choose_work_ball G hxN hα (show 0 < β/4 by positivity)
  let W := ball x r
  have hxW : x ∈ W := mem_ball_self hr
  obtain ⟨q,hqW,hqout⟩ : ∃ q ∈ W, f.l x < f.l q := by
    let v := e (sphereParameter f.i)-x
    have pos : 0 < f.l v := by rw [map_sub]; exact sub_pos.mpr f.outward
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => by rw [h,map_zero] at pos; exact (lt_irrefl _) pos)
    let k := r/(2*‖v‖)
    have hk : 0 < k := div_pos hr (by positivity)
    refine ⟨x+k • v,?_,?_⟩
    · apply mem_ball.mpr
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hk.le]
      have heq : k*‖v‖ = r/2 := by dsimp [k]; field_simp
      exact heq.symm ▸ half_lt_self hr
    · rw [map_add,map_smul,smul_eq_mul]
      linarith [mul_pos hk pos]
  have hqx : q ∉ D := fun h => (not_le_of_gt hqout) ((f.face q (sub hqW).1.1).mp h)
  have hB : G '' closedBall (0:E) 1 = D := chart_solid f.s
  have hqoutside : 1 < ‖G.symm q‖ := by
    apply lt_of_not_ge
    intro h
    exact hqx (hB.subset ⟨G.symm q,mem_closedBall_zero_iff.mpr h,G.apply_symm_apply q⟩)
  have allNear (y : E) (hy : y ∈ W) : ‖G.symm y‖ < 1+β/2 := by
    have h := hinv y hy x hxW
    rw [show G.symm x = u from G.symm_apply_apply u,dist_eq_norm] at h
    have ht := norm_add_le (G.symm y-u) u
    rw [sub_add_cancel,hu] at ht
    linarith
  let zbad := (1+β/4) • p
  have hzbn : ‖zbad‖ = 1+β/4 := by
    rw [show zbad = (1+β/4) • p from rfl,norm_smul,Real.norm_of_nonneg (by positivity),hp,mul_one]
  have hzb : zbad ∈ annulus β := by change 1 < ‖zbad‖ ∧ ‖zbad‖ < 1+β/2; rw [hzbn]; constructor <;> linarith
  obtain ⟨J,_,fix,hJq⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl (annulus_open β)
    (annulus_connected β) ⟨hqoutside,allNear q hqW⟩ hzb
  have hfixB : EqOn J id (closedBall (0:E) 1) := fun z hz =>
    fix (fun h => (not_lt_of_ge (mem_closedBall_zero_iff.mp hz)) h.1)
  let F := J.symm.trans G
  have hFB : F '' closedBall (0:E) 1 = D := by
    have hF : EqOn F G (closedBall (0:E) 1) := by
      intro z hz
      have hj : J z = z := hfixB hz
      change G (J.symm z) = G z
      rw [show J.symm z = z from J.symm_apply_eq.mpr hj.symm]
    exact (hF.image_eq).trans hB
  have hFF : F '' sphere (0:E) 1 = frontier D := by
    rw [← hFB,← F.image_frontier,frontier_closedBall (0:E) one_ne_zero]
  let s : Stage {a} univ := ⟨D,f.s.pl,f.s.inside,f.s.core,f.s.precision,F,hFF⟩
  have hfOn (z : E) (hz : z ∈ closedBall (0:E) 1) : F z = G z := by
    have hj : J z = z := hfixB hz
    change G (J.symm z) = G z
    rw [show J.symm z = z from J.symm_apply_eq.mpr hj.symm]
  have hFinv (y : E) : F.symm y = J (G.symm y) := rfl
  have hnear (y : E) (hy : y ∈ W) : ‖F.symm y‖ < 1+β/2 := by
    rw [hFinv]
    by_cases h : G.symm y ∈ annulus β
    · exact (stays J fix h).2
    · have he : J (G.symm y) = G.symm y := fix h
      rw [he]
      exact allNear y hy
  have hT : D ∪ W ⊆ captureTube s α β := by
    intro y hy
    rcases hy with hy | hy
    · obtain ⟨z,hz,rfl⟩ := hFB.symm.subset hy
      exact ⟨f.s.inside hy,mem_thickening_iff.mpr ⟨_,hy,by simpa using hα⟩,
        ⟨z,mem_thickening_iff.mpr ⟨z,hz,by simpa using hβ⟩,rfl⟩⟩
    · have hpre : F.symm y ∈ thickening β (closedBall (0:E) 1) := by
        rw [thickening_closedBall hβ zero_le_one]
        exact mem_ball_zero_iff.mpr ((hnear y hy).trans (by linarith))
      exact ⟨(sub hy).1.2,mem_thickening_iff.mpr ⟨x,hxD,(sub hy).2⟩,
        ⟨F.symm y,hpre,F.apply_symm_apply y⟩⟩
  have hDC : IsPreconnected D := hB ▸
    (convex_closedBall (0:E) 1).isPreconnected.image G G.continuous.continuousOn
  have hconn := IsPreconnected.union x hxD hxW hDC (convex_ball x r).isPreconnected
  have hcomp := hconn.subset_connectedComponentIn
    (show a ∈ D ∪ W from Or.inl (interior_subset (f.s.core (mem_singleton a)))) hT
  let O₀ := (W \ D) ∩ F.symm ⁻¹' ball p (β/2)
  have hOo : IsOpen O₀ := (isOpen_ball.sdiff f.s.pl.isPolyhedron.isClosed).inter
    (isOpen_ball.preimage F.symm.continuous)
  have hdz : dist zbad p = β/4 := by
    rw [dist_eq_norm,show zbad-p = (β/4) • p by dsimp [zbad]; module,norm_smul,
      Real.norm_of_nonneg (by positivity),hp,mul_one]
  have hqO : q ∈ O₀ := by
    refine ⟨⟨hqW,hqx⟩,?_⟩
    change dist (F.symm q) p < β/2
    rw [hFinv,hJq,hdz]
    linarith
  obtain ⟨O,hO,hq',hsub⟩ := h𝓑.exists_subset_of_mem_open hqO hOo
  have bad (y : E) (hy : y ∈ O) (z : E) (hz : z ∈ closedBall (0:E) 1)
      (hβz : dist (F.symm y) z ≤ β) : α < dist y (F z) := by
    have hzp : dist z p < δ := by
      have h₁ : dist z (F.symm y) ≤ β := (dist_comm _ _).trans_le hβz
      have h₂ : dist (F.symm y) p < β/2 := (hsub hy).2
      exact (dist_triangle z (F.symm y) p).trans_lt (by linarith)
    have hGnear : dist (G z) (G p) < α := close hzp
    have hWx : dist x y < α := (dist_comm _ _).trans_lt (sub (hsub hy).1.1).2
    rw [hfOn _ hz]
    have htri := dist_triangle x y (G p)
    have htri' := dist_triangle y (G z) (G p)
    linarith
  refine ⟨s,α,β,O,rfl,hfOn,⟨hα,hαε⟩,⟨hβ,hβε⟩,hO,⟨q,hq'⟩,fun y hy => hcomp (Or.inr (hsub hy).1.1),
    disjoint_left.mpr (fun y hy => (hsub hy).1.2),bad,?_⟩
  intro H hf hi
  apply disjoint_left.mpr
  rintro _ hy ⟨z,hz,rfl⟩
  have he := hi (H z)
  rw [H.symm_apply_apply,dist_comm] at he
  exact (not_le_of_gt (bad (H z) hy z hz he)) (hf z)

end RauzyN4.BingCoupledCaptureBudget

