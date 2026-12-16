import DifferentialGeometry.Topology.Homotopy.SphereRadial
import DifferentialGeometry.Topology.Homotopy.SphereFilling
import DifferentialGeometry.Topology.FixedPoint.Brouwer
import DifferentialGeometry.Topology.Connected.PhragmenBrouwer
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! A separator in a cylinder over the two-sphere meets every value of any
continuous sphere labelling extending the identity on the bottom. -/
noncomputable section
open Set Metric Topology DifferentialGeometry.Topology
namespace RauzyN4.BingSphereLabelBarrier
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S2 := ↥(sphere (0 : E) 1)
abbrev Cylinder := S2 × unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem radius_one_hits_all (b : C(Cylinder,S2)) (k : C(Cylinder,ℝ))
    (hk : ∀ z, 0 ≤ k z) (h₀ : ∀ q, k (q,0) = 2) (h₁ : ∀ q, k (q,1) = 0)
    (hb : ∀ q, b (q,0) = q) (p : S2) : ∃ z, k z = 1 ∧ b z = p := by
  by_contra hn
  let g : C(Cylinder,E) := ⟨fun z => k z • (b z : E) - (p : E),
    (k.continuous.smul (continuous_subtype_val.comp b.continuous)).sub continuous_const⟩
  have hpn := mem_sphere_zero_iff_norm.mp p.property
  have hg (z : Cylinder) : g z ≠ 0 := by
    intro hz
    have he : k z • (b z : E) = (p : E) := sub_eq_zero.mp hz
    have h := congrArg norm he
    rw [norm_smul, Real.norm_of_nonneg (hk z), mem_sphere_zero_iff_norm.mp (b z).property,
      mul_one,hpn] at h
    exact hn ⟨z,h,Subtype.ext (by simpa [h] using he)⟩
  let n : C(Cylinder,S2) := {
    toFun := fun z => ⟨NormedSpace.normalize (g z),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hg z))⟩
    continuous_toFun := (((continuous_norm.comp g.continuous).inv₀
      (fun z => norm_ne_zero_iff.mpr (hg z))).smul g.continuous).subtype_mk _ }
  have hp : (p : E) ∈ ball 0 2 := by rw [mem_ball_zero_iff,hpn]; norm_num
  let hh : (sphereRadialMap (0 : E) 2 (p : E) hp).Homotopy (ContinuousMap.const _ (-p)) := {
    toFun := fun z => n (z.2,z.1)
    continuous_toFun := n.continuous.comp continuous_swap
    map_zero_left := by
      intro q
      apply Subtype.ext
      simp [n,g,NormedSpace.normalize,h₀,hb,sphereRadialMap_apply]
    map_one_left := by
      intro q
      apply Subtype.ext
      simp [n,g,NormedSpace.normalize,h₁,hpn] }
  have bad : (ContinuousMap.id S2).Nullhomotopic :=
    ⟨-p,⟨(sphereRadialHomotopy (0 : E) 2 (p : E) hp).trans hh⟩⟩
  obtain ⟨u,hu⟩ := exists_continuous_closedBall_of_nullhomotopic bad
  exact FixedPoint.not_exists_retraction_closedBall_sphere (E := E) (by simp)
    ⟨u,u.continuous,fun x => DFunLike.congr_fun hu x⟩

theorem separator_hits_all {T A C : Set E} (hT : Separates T A C)
    (X : C(Cylinder,E)) (b : C(Cylinder,S2))
    (hA : ∀ q, X (q,0) ∈ A) (hC : ∀ q, X (q,1) ∈ C)
    (hb : ∀ q, b (q,0) = q) (p : S2) :
    ∃ z, X z ∈ T ∧ b z = p := by
  obtain ⟨U,V,hU,hV,hd,huv,hAU,hCV⟩ := hT
  have unc : Uᶜ.Nonempty := ⟨X (p,1), fun hx => Set.disjoint_left.mp hd hx (hCV (hC p))⟩
  have vnc : Vᶜ.Nonempty := ⟨X (p,0), Set.disjoint_left.mp hd (hAU (hA p))⟩
  let σ : C(Cylinder,ℝ) := ⟨fun z => infDist (X z) Uᶜ - infDist (X z) Vᶜ,
    (((continuous_infDist_pt Uᶜ).comp X.continuous).sub ((continuous_infDist_pt Vᶜ).comp X.continuous))⟩
  have pos (z : Cylinder) (hz : X z ∈ U) : 0 < σ z := by
    change 0 < infDist (X z) Uᶜ - infDist (X z) Vᶜ
    rw [infDist_zero_of_mem (show X z ∈ Vᶜ from Set.disjoint_left.mp hd hz),sub_zero,
      ← infDist_pos_iff_notMem_closure unc,hU.isClosed_compl.closure_eq]
    exact fun h => h hz
  have neg (z : Cylinder) (hz : X z ∈ V) : σ z < 0 := by
    change infDist (X z) Uᶜ - infDist (X z) Vᶜ < 0
    rw [infDist_zero_of_mem (show X z ∈ Uᶜ from fun h => Set.disjoint_left.mp hd h hz),
      zero_sub,neg_lt_zero,← infDist_pos_iff_notMem_closure vnc,hV.isClosed_compl.closure_eq]
    exact fun h => h hz
  let d : C(S2,ℝ) := ⟨fun q => min (σ (q,0)) (-σ (q,1)),
    (σ.continuous.comp (continuous_id.prodMk continuous_const)).min
      (σ.continuous.comp (continuous_id.prodMk continuous_const)).neg⟩
  have hdpos (q : S2) : 0 < d q :=
    lt_min (pos _ (hAU (hA q))) (neg_pos.mpr (neg _ (hCV (hC q))))
  let k : C(Cylinder,ℝ) := ⟨fun z => max 0 (min 2 (1 + σ z / d z.1)),
    continuous_const.max (continuous_const.min (continuous_const.add
      (σ.continuous.div (d.continuous.comp continuous_fst) (fun z => (hdpos z.1).ne'))))⟩
  have k₀ (q : S2) : k (q,0) = 2 := by
    have h : (1 : ℝ) ≤ σ (q,0) / d q := (one_le_div (hdpos q)).mpr (min_le_left _ _)
    change max 0 (min 2 (1 + σ (q,0) / d q)) = 2
    rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  have k₁ (q : S2) : k (q,1) = 0 := by
    have hdq : d q ≤ -σ (q,1) := min_le_right _ _
    have h : σ (q,1) / d q ≤ -1 := (div_le_iff₀ (hdpos q)).mpr (by linarith)
    change max 0 (min 2 (1 + σ (q,1) / d q)) = 0
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  obtain ⟨z,hz,he⟩ := radius_one_hits_all b k (fun _ => le_max_left _ _) k₀ k₁ hb p
  change max 0 (min 2 (1 + σ z / d z.1)) = 1 at hz
  have hzero : σ z = 0 := by
    have hs : σ z / d z.1 = 0 := by
      simp only [max_def,min_def] at hz
      split_ifs at hz <;> linarith
    exact (div_eq_zero_iff.mp hs).resolve_right (hdpos _).ne'
  refine ⟨z,?_,he⟩
  by_contra haway
  have huvz : X z ∈ U ∪ V := huv.symm ▸ (show X z ∈ Tᶜ from haway)
  rcases huvz with hu | hv
  · exact (pos z hu).ne' hzero
  · exact (neg z hv).ne hzero
end RauzyN4.BingSphereLabelBarrier
