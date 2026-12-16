import RauzyN4.BingLocalSolidPush
import Mathlib.Topology.TietzeExtension

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingLocalizedWeightedAdvance
open BingOriginalSphereRetraction BingStableChartCorrection R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- A nonnegative fraction of one direction decreases every residual sufficiently
close to that direction. This estimate includes the cutoff transition region. -/
private theorem norm_decrease {x y v : E} {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hnear : ‖(y-x)-v‖ ≤ ‖v‖/4) :
    dist (x+s • v) y + s*(‖v‖/2) ≤ dist x y := by
  have hnorm : ‖v‖ ≤ dist x y + ‖(y-x)-v‖ := by
    have h := norm_sub_le (y-x) ((y-x)-v)
    rw [show (y-x)-((y-x)-v) = v by abel] at h
    have hd : dist x y = ‖y-x‖ := by rw [dist_comm,dist_eq_norm]
    rw [hd]
    exact h
  have hgap : ‖v‖/2 ≤ dist x y - ‖(y-x)-v‖ := by linarith
  let z := x+s • (y-x)
  have hid : z-y = (1-s) • (x-y) := by dsimp [z]; module
  have htarget : dist z y = (1-s)*dist x y := by
    rw [dist_eq_norm,hid,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs1),dist_eq_norm]
  have herr : dist (x+s • v) z = s*‖(y-x)-v‖ := by
    dsimp [z]
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hs]
    congr 1
    rw [dist_comm,dist_eq_norm]
  have htri := dist_triangle (x+s • v) z y
  rw [herr,htarget] at htri
  nlinarith only [htri,mul_le_mul_of_nonneg_left hgap hs]

/-- One actual supported PL change works for every ambient chart sufficiently
close to a reference chart in both directions. It never increases the error at
any sphere parameter and has a fixed positive gain at the selected parameter.
Only this one reference image point is required to lie in the open original
side. Both budgets concern the actual composed charts on the whole space. -/
theorem localized_nonincrease (G : E ≃ₜ E) (p0 : S2) {a : E} {α β : ℝ}
    (hp : G p0.val ∈ euclideanInside \ {a}) (hα : 0 < α) (hβ : 0 < β) :
    ∃ (H : E ≃ₜ E) (δ b : ℝ), 0 < δ ∧ 0 < b ∧
      IsPLHomeomorphOn H univ univ ∧ EqOn H id (euclideanInside \ {a})ᶜ ∧
      ∀ F : E ≃ₜ E, BiClose δ F G →
        (∀ x : E, dist ((F.trans H) x) (F x) < α) ∧
        (∀ y : E, dist ((F.trans H).symm y) (F.symm y) < β) ∧
        (∀ p : S2, dist ((F.trans H) p.val) (e p) ≤ dist (F p.val) (e p)) ∧
        dist ((F.trans H) p0.val) (e p0) + b ≤ dist (F p0.val) (e p0) := by
  classical
  let x0 := G p0.val
  let v := e p0-x0
  let c := ‖v‖
  have hv : v ≠ 0 := by
    intro hz
    have he : e p0 = x0 := sub_eq_zero.mp hz
    have hi : e p0 ∈ euclideanInside := he.symm ▸ hp.1
    exact actualComplementPair.left_subset_compl hi
      (boundaryEmbedding_range.subset (mem_range_self p0))
  have hc : 0 < c := norm_pos_iff.mpr hv
  let P := G '' sphere (0:E) 1
  have hP : IsCompact P := (isCompact_sphere (0:E) 1).image G.continuous
  let g : S2 ≃ₜ P := G.image _
  let label : C(P,E) := e.comp (g.symm : C(P,S2))
  let : TietzeExtension.{0} E := TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  obtain ⟨L,hL⟩ := ContinuousMap.exists_restrict_eq hP.isClosed label
  have hmatch (p : S2) : L (G p.val) = e p := by
    have hl : L (g p).val = label (g p) := DFunLike.congr_fun hL (g p)
    exact hl.trans (congrArg e (g.symm_apply_apply p))
  let V := (euclideanInside \ {a}) ∩
    (ball x0 (α/4) ∩ (G.symm ⁻¹' ball p0.val (β/8) ∩
      (fun x : E => L x-x) ⁻¹' ball v (c/8)))
  have hV : IsOpen V := (euclideanInside_isOpen.sdiff isClosed_singleton).inter
    (isOpen_ball.inter ((isOpen_ball.preimage G.symm.continuous).inter
      (isOpen_ball.preimage (L.continuous.sub continuous_id))))
  have hxV : x0 ∈ V := by
    refine ⟨hp,mem_ball_self (by positivity),?_,?_⟩
    · change dist (G.symm (G p0.val)) p0.val < β/8
      rw [G.symm_apply_apply,dist_self]
      positivity
    · change dist (L (G p0.val)-G p0.val) (e p0-G p0.val) < c/8
      rw [hmatch p0,dist_self]
      positivity
  obtain ⟨R,hR,hRV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hxV)
  let O := ball x0 (R/4)
  have hOV : O ⊆ V := by
    intro x hx
    exact hRV (ball_subset_ball (by linarith : R/4 ≤ R) hx)
  obtain ⟨f,k,hpl,hlip,hbound,hone,hoff⟩ :=
    exists_piecewiseAffine_lipschitz_cutoff_at (ball_mem_nhds x0 (by positivity : 0 < R/4))
  obtain ⟨t0,ht0,hk0⟩ := exists_pos_mul_lt (a := (1:ℝ)) zero_lt_one ((k:ℝ)*‖v‖)
  let t := min t0 1
  have ht : 0 < t := lt_min ht0 zero_lt_one
  have ht1 : t ≤ 1 := min_le_right ..
  let w := t • v
  let move (x : E) := f x • w
  have hmove : IsPiecewiseAffineOn move univ :=
    hpl.affine_comp (LinearMap.toSpanSingleton ℝ E w).toAffineMap
  have hLip : LipschitzWith (k*‖w‖₊) move := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x • w) (f y • w) ≤ ((k:ℝ)*‖w‖)*dist x y
    rw [dist_eq_norm,← sub_smul,norm_smul]
    have he := hlip.dist_le_mul x y
    rw [dist_eq_norm] at he
    exact (mul_le_mul_of_nonneg_right he (norm_nonneg w)).trans_eq (by ring)
  have hsmall : k*‖w‖₊ < 1 := by
    change (k:ℝ)*‖t • v‖ < 1
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    calc (k:ℝ)*(t*‖v‖) = ((k:ℝ)*‖v‖)*t := by ring
      _ ≤ ((k:ℝ)*‖v‖)*t0 := mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)
      _ < 1 := hk0
  have hpa := isPLHomeomorphOn_id_add_of_lipschitz hmove hLip hsmall
  let H := (Homeomorph.Set.univ E).symm.trans (hpa.homeomorph.trans (Homeomorph.Set.univ E))
  have form (x : E) : H x = x+(f x*t) • v := by
    change x+f x • (t • v) = _
    rw [smul_smul]
  have hfix : EqOn H id Oᶜ := by
    intro x hx
    have hz : f x = 0 := hoff hx
    simp [form,hz]
  have hinvfix : EqOn H.symm id Oᶜ := fun x hx => H.symm_apply_eq.mpr (hfix hx).symm
  obtain ⟨ζ,hζ,hζf⟩ := Metric.mem_nhds_iff.mp hone
  let δ := min ζ (min (R/4) (min (c/8) (β/8)))
  have hδ : 0 < δ := lt_min hζ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδζ : δ ≤ ζ := min_le_left ..
  have hδR : δ ≤ R/4 := (min_le_right ..).trans (min_le_left ..)
  have hδc : δ ≤ c/8 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hδβ : δ ≤ β/8 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨H,δ,t*(c/2),hδ,mul_pos ht (half_pos hc),hpa,
    hfix.mono (compl_subset_compl.mpr (fun x hx => (hOV hx).1)),?_⟩
  intro F hFG
  have near (p : S2) (hx : F p.val ∈ O) : ‖(e p-F p.val)-v‖ < c/4 := by
    have hgp : G p.val ∈ ball x0 R := by
      have ha : dist (G p.val) (F p.val) < R/4 :=
        (dist_comm _ _).trans_lt ((hFG.1 p.val).trans_le hδR)
      have hb : dist (F p.val) x0 < R/4 := hx
      exact mem_ball.mpr ((dist_triangle (G p.val) (F p.val) x0).trans_lt (by linarith))
    have hgap : dist (e p-G p.val) v < c/8 := by
      have h := (hRV hgp).2.2.2
      change dist (L (G p.val)-G p.val) v < c/8 at h
      simpa only [hmatch p] using h
    have hdiff : dist (e p-F p.val) (e p-G p.val) < c/8 := by
      rw [dist_eq_norm,show (e p-F p.val)-(e p-G p.val) = G p.val-F p.val by abel,
        ← dist_eq_norm]
      exact (dist_comm _ _).trans_lt ((hFG.1 p.val).trans_le hδc)
    rw [← dist_eq_norm]
    exact (dist_triangle (e p-F p.val) (e p-G p.val) v).trans_lt (by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    change dist (H (F x)) (F x) < α
    by_cases hx : F x ∈ O
    · have hstay := stays H hfix hx
      have ha : dist (H (F x)) x0 < α/4 := (hOV hstay).2.1
      have hb : dist (F x) x0 < α/4 := (hOV hx).2.1
      exact (dist_triangle_right (H (F x)) (F x) x0).trans_lt (by linarith)
    · rw [hfix hx,id_eq,dist_self]
      exact hα
  · intro y
    change dist (F.symm (H.symm y)) (F.symm y) < β
    by_cases hy : y ∈ O
    · have hstay := stays H.symm hinvfix hy
      have ha : dist (G.symm (H.symm y)) p0.val < β/8 := (hOV hstay).2.2.1
      have hb : dist (G.symm y) p0.val < β/8 := (hOV hy).2.2.1
      have hc0 := (hFG.2 (H.symm y)).trans_le hδβ
      have hc1 := (hFG.2 y).trans_le hδβ
      have hd0 := dist_triangle (F.symm (H.symm y)) (G.symm (H.symm y)) p0.val
      have hd1 := dist_triangle (F.symm y) (G.symm y) p0.val
      have hd2 := dist_triangle_right (F.symm (H.symm y)) (F.symm y) p0.val
      linarith
    · rw [hinvfix hy,id_eq,dist_self]
      exact hβ
  · intro p
    change dist (H (F p.val)) (e p) ≤ dist (F p.val) (e p)
    by_cases hx : F p.val ∈ O
    · have hu : 0 ≤ f (F p.val)*t := mul_nonneg (hbound _).1 ht.le
      have hu1 : f (F p.val)*t ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hbound _).2 ht.le).trans (by simpa using ht1)
      have hh := norm_decrease (x := F p.val) (y := e p) (v := v) hu hu1 (near p hx).le
      rw [form]
      exact (le_add_of_nonneg_right (mul_nonneg hu (div_nonneg (norm_nonneg _) (by norm_num)))).trans hh
    · rw [hfix hx,id_eq]
  · have hpO : F p0.val ∈ O := mem_ball.mpr ((hFG.1 p0.val).trans_le hδR)
    have hpone : f (F p0.val) = 1 := hζf (mem_ball.mpr ((hFG.1 p0.val).trans_le hδζ))
    change dist (H (F p0.val)) (e p0)+t*(c/2) ≤ dist (F p0.val) (e p0)
    rw [form,hpone,one_mul]
    exact norm_decrease ht.le ht1 (near p0 hpO).le

end RauzyN4.BingLocalizedWeightedAdvance
