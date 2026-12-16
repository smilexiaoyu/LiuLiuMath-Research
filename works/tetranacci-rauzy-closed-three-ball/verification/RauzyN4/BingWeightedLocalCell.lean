import RauzyN4.BingWeightedGreedyChain

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingWeightedLocalCell
open BingOriginalSphereRetraction BingStableChartCorrection R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

private theorem descent {x y v : E} {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hnear : ‖(y-x)-v‖ ≤ ‖v‖/4) :
    dist (x+s • v) y + s*(‖v‖/2) ≤ dist x y := by
  have hnorm : ‖v‖ ≤ dist x y + ‖(y-x)-v‖ := by
    have h := norm_sub_le (y-x) ((y-x)-v)
    rw [show (y-x)-((y-x)-v) = v by abel] at h
    rw [dist_comm x y,dist_eq_norm]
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

/-- A directed change by nonnegative multiples of the marked displacement. -/
def MovesToward (P : E ≃ₜ E) (x y : E) : Prop :=
  ∃ f : E → ℝ, (∀ z, 0 ≤ f z) ∧ 0 < f x ∧ ∀ z, P z = z + f z • (y-x)

/-- One small inverse cell near the marked image suffices for an actual, fixed
positive forward gain. No reference ambient chart or forward modulus is used.
The very same PL change works for every chart satisfying the two local tests. -/
theorem fixed_push (p₀ : S2) {x₀ : E} (hx : x₀ ∈ euclideanInside)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ ρ > 0, ∀ V ∈ 𝓝 x₀,
    ∃ (P : E ≃ₜ E) (R δ b : ℝ), 0 < R ∧ 0 < δ ∧ δ ≤ R ∧ 0 < b ∧
      ball x₀ R ⊆ V ∧ IsPLHomeomorphOn P univ univ ∧ EqOn P id (ball x₀ R)ᶜ ∧ MovesToward P x₀ (e p₀) ∧
      ∀ F : E ≃ₜ E, F p₀.val ∈ ball x₀ δ → MapsTo F.symm (ball x₀ R) (ball p₀.val ρ) →
        (∀ x, dist ((F.trans P) x) (F x) < α) ∧
        (∀ y, dist ((F.trans P).symm y) (F.symm y) < β) ∧
        (∀ p : S2, dist ((F.trans P) p.val) (e p) ≤ dist (F p.val) (e p)) ∧
        dist ((F.trans P) p₀.val) (e p₀) + b ≤ dist (F p₀.val) (e p₀) := by
  let v := e p₀-x₀
  let c := ‖v‖
  have hc : 0 < c := by
    apply norm_pos_iff.mpr
    intro hz
    have he : e p₀ = x₀ := sub_eq_zero.mp hz
    exact actualComplementPair.left_subset_compl (he.symm ▸ hx)
      (boundaryEmbedding_range.subset (mem_range_self p₀))
  obtain ⟨r₀,hr₀,near⟩ := Metric.continuousAt_iff.mp e.continuous.continuousAt (c/8) (by positivity)
  let ρ := min r₀ (β/4)
  have hρ : 0 < ρ := lt_min hr₀ (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro V hV
  obtain ⟨R₀,hR₀,hRV⟩ := Metric.mem_nhds_iff.mp hV
  let R := min R₀ (min (α/4) (c/8))
  have hR : 0 < R := lt_min hR₀ (lt_min (by positivity) (by positivity))
  have hRα : R ≤ α/4 := (min_le_right ..).trans (min_le_left ..)
  have hRc : R ≤ c/8 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨f,k,hpl,hlip,hbound,hone,hoff⟩ := exists_piecewiseAffine_lipschitz_cutoff_at (ball_mem_nhds x₀ hR)
  obtain ⟨t₀,ht₀,hk₀⟩ := exists_pos_mul_lt (a := (1:ℝ)) zero_lt_one ((k:ℝ)*‖v‖)
  let t := min t₀ 1
  have ht : 0 < t := lt_min ht₀ zero_lt_one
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
    have hh := hlip.dist_le_mul x y
    rw [dist_eq_norm] at hh
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg w)).trans_eq (by ring)
  have hsmall : k*‖w‖₊ < 1 := by
    change (k:ℝ)*‖t • v‖ < 1
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    calc (k:ℝ)*(t*‖v‖) = ((k:ℝ)*‖v‖)*t := by ring
      _ ≤ ((k:ℝ)*‖v‖)*t₀ := mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)
      _ < 1 := hk₀
  have hpa := isPLHomeomorphOn_id_add_of_lipschitz hmove hLip hsmall
  let P := (Homeomorph.Set.univ E).symm.trans (hpa.homeomorph.trans (Homeomorph.Set.univ E))
  have form (x : E) : P x = x+(f x*t) • v := by
    change x+f x • (t • v) = _ 
    rw [smul_smul]
  have hfix : EqOn P id (ball x₀ R)ᶜ := by
    intro x hx
    rw [form,hoff hx,zero_mul,zero_smul,add_zero,id_eq]
  have hi : EqOn P.symm id (ball x₀ R)ᶜ := fun x hx => P.symm_apply_eq.mpr (hfix hx).symm
  obtain ⟨ζ,hζ,hζf⟩ := Metric.mem_nhds_iff.mp hone
  let δ := min ζ R
  have hδ : 0 < δ := lt_min hζ hR
  have hδR : δ ≤ R := min_le_right ..
  have hδζ : δ ≤ ζ := min_le_left ..
  refine ⟨P,R,δ,t*(c/2),hR,hδ,hδR,mul_pos ht (half_pos hc),
    (ball_subset_ball (min_le_left ..)).trans hRV,hpa,hfix,?_,?_⟩
  · have hcenter : f x₀ = 1 := hζf (mem_ball_self hζ)
    refine ⟨fun x => f x*t,fun z => mul_nonneg (hbound z).1 ht.le,?_,form⟩
    simpa only [hcenter,one_mul] using ht
  intro F hF hcell
  have small (p : S2) (hp : F p.val ∈ ball x₀ R) : ‖(e p-F p.val)-v‖ ≤ c/4 := by
    have hp' := hcell hp
    rw [F.symm_apply_apply] at hp'
    have hd : dist p p₀ < r₀ := (mem_ball.mp hp').trans_le (min_le_left ..)
    have he := near hd
    have hy := (mem_ball.mp hp).trans_le hRc
    rw [show (e p-F p.val)-v = (e p-e p₀)+(x₀-F p.val) by dsimp [v]; abel]
    have hnorm := norm_add_le (e p-e p₀) (x₀-F p.val)
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm x₀] at hnorm
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro z
    change dist (P (F z)) (F z) < α
    by_cases h : F z ∈ ball x₀ R
    · have h' := mem_ball.mp (stays P hfix h)
      exact (dist_triangle_right (P (F z)) (F z) x₀).trans_lt (by linarith [mem_ball.mp h])
    · rw [hfix h,id_eq,dist_self]
      exact hα
  · intro z
    change dist (F.symm (P.symm z)) (F.symm z) < β
    by_cases hz : z ∈ ball x₀ R
    · have h0 := mem_ball.mp (hcell (stays P.symm hi hz))
      have h1 := mem_ball.mp (hcell hz)
      have hb : ρ ≤ β/4 := min_le_right ..
      exact (dist_triangle_right (F.symm (P.symm z)) (F.symm z) p₀.val).trans_lt (by linarith)
    · rw [hi hz,id_eq,dist_self]
      exact hβ
  · intro p
    change dist (P (F p.val)) (e p) ≤ dist (F p.val) (e p)
    by_cases hp : F p.val ∈ ball x₀ R
    · have hu : 0 ≤ f (F p.val)*t := mul_nonneg (hbound _).1 ht.le
      have hu1 : f (F p.val)*t ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hbound _).2 ht.le).trans (by simpa using ht1)
      have hh := descent (x := F p.val) (y := e p) (v := v) hu hu1 (small p hp)
      rw [form]
      exact (le_add_of_nonneg_right (mul_nonneg hu (half_pos hc).le)).trans hh
    · rw [hfix hp,id_eq]
  · have hO := ball_subset_ball hδR hF
    have hOne := hζf (ball_subset_ball hδζ hF)
    change dist (P (F p₀.val)) (e p₀)+t*(c/2) ≤ dist (F p₀.val) (e p₀)
    rw [form,hOne,one_mul]
    exact descent ht.le ht1 (small p₀ hO)

end RauzyN4.BingWeightedLocalCell

