import RauzyN4.BingActualParametrizedCollar
import RauzyN4.BingStableChartCorrection
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingLocalSolidPush
open BingOriginalSphereRetraction BingStableChartCorrection

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem convex_chart {D : Set E} (hD : IsPLBall 3 D) :
    ∃ φ : E ≃ₜ E, IsPLHomeomorphOn φ univ univ ∧ Convex ℝ (φ '' D) := by
  obtain ⟨T,φ,hT,hn,hpl,hfr,_⟩ := hD.isPLSphere_frontier.isSimplyEmbedded.2 univ convex_univ
    isOpen_univ (subset_univ _)
  have h := DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hD.isPolyhedron.isCompact.image φ.continuous)
    (φ.image_interior D ▸ hD.interior_nonempty.image φ) (convex_convexHull ℝ (T : Set E))
    ((hasPushProperty_convexHull_simplex T hT hn).1.isPolyhedron.isClosed) ((φ.image_frontier D).symm.trans hfr)
  exact ⟨φ,hpl,h.symm ▸ convex_convexHull ℝ _⟩

/-- A signed PL bump aimed towards an interior point of a convex solid. Wherever
the cutoff is positive on the solid it moves the point into the open interior. -/
private theorem convex_inward {D U : Set E} (hD : Convex ℝ D) (hDi : (interior D).Nonempty)
    {p : E} (hp : p ∈ D) (hU : U ∈ 𝓝 p) :
    ∃ H : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧ EqOn H id Uᶜ ∧
      H p ∈ interior D ∧ ∀ x ∈ D, H x = x ∨ H x ∈ interior D := by
  obtain ⟨c,hc⟩ := hDi
  let d := c - p
  let V := U ∩ ((fun x : E => x + d) ⁻¹' interior D)
  have hv : V ∈ 𝓝 p := Filter.inter_mem hU
    ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (show p + d ∈ interior D by simpa [d] using hc)))
  obtain ⟨f,k,hpl,hlip,hbound,hone,hoff⟩ := exists_piecewiseAffine_lipschitz_cutoff_at hv
  obtain ⟨t₀,ht₀,hk₀⟩ := exists_pos_mul_lt (a := (1:ℝ)) zero_lt_one ((k:ℝ) * ‖d‖)
  let t := min t₀ 1
  have ht : 0 < t := lt_min ht₀ zero_lt_one
  have ht₁ : t ≤ 1 := min_le_right .. 
  let v := t • d
  let F (x : E) := f x • v
  have hF : IsPiecewiseAffineOn F univ := hpl.affine_comp (LinearMap.toSpanSingleton ℝ E v).toAffineMap
  have hl : LipschitzWith (k * ‖v‖₊) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x • v) (f y • v) ≤ ((k:ℝ)*‖v‖) * dist x y
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    have he := hlip.dist_le_mul x y
    rw [dist_eq_norm] at he
    exact (mul_le_mul_of_nonneg_right he (norm_nonneg v)).trans_eq (by ring)
  have hsmall : k * ‖v‖₊ < 1 := by
    change (k:ℝ) * ‖t • d‖ < 1
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    calc (k:ℝ) * (t * ‖d‖) = ((k:ℝ) * ‖d‖) * t := by ring
      _ ≤ ((k:ℝ)*‖d‖) * t₀ := mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)
      _ < _ := hk₀
  have hpa := isPLHomeomorphOn_id_add_of_lipschitz hF hl hsmall
  let H := (Homeomorph.Set.univ E).symm.trans (hpa.homeomorph.trans (Homeomorph.Set.univ E))
  have form (x : E) : H x = x + (f x * t) • d := by
    change x + f x • t • d = _
    rw [smul_smul]
  have enters {x : E} (hx : x ∈ D) (hf : 0 < f x) : H x ∈ interior D := by
    have hxV : x ∈ V := by
      by_contra h
      exact hf.ne' (hoff h)
    rw [form]
    exact hD.add_smul_mem_interior hx hxV.2 ⟨mul_pos hf ht,
      (mul_le_mul_of_nonneg_right (hbound x).2 ht.le).trans (by simpa using ht₁)⟩
  have hfp : f p = 1 := (show p ∈ f ⁻¹' ({1} : Set ℝ) from mem_of_mem_nhds hone)
  refine ⟨H,hpa,?_,enters hp (hfp ▸ zero_lt_one),?_⟩
  · intro x hx
    have hz : f x = 0 := hoff (fun h => hx h.1)
    simp [form,hz]
  · intro x hx
    rcases eq_or_lt_of_le (hbound x).1 with h | h
    · exact Or.inl (by simp [form,← h])
    · exact Or.inr (enters hx h)

/-- An actual PL push supported in an arbitrary neighborhood of this frontier
point. The solid is preserved setwise by inclusion. Each moved point of the
old solid enters its interior, and the chosen point drops out of the new solid. -/
theorem inward_at {D U : Set E} (hD : IsPLBall 3 D) {p : E} (hp : p ∈ frontier D) (hU : U ∈ 𝓝 p) :
    ∃ H : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧ EqOn H id Uᶜ ∧ H p ∈ interior D ∧
      (∀ x ∈ D, H x = x ∨ H x ∈ interior D) ∧ H '' D ⊆ D ∧ p ∉ H '' D := by
  obtain ⟨φ,hφ,hcv⟩ := convex_chart hD
  have hn : φ '' U ∈ 𝓝 (φ p) := φ.isOpenMap.image_mem_nhds hU
  obtain ⟨J,hJ,hfix,hjp,hmove⟩ := convex_inward hcv
    (φ.image_interior D ▸ hD.interior_nonempty.image φ)
    (mem_image_of_mem φ (hD.isPolyhedron.isClosed.frontier_subset hp)) hn
  let H := φ.trans (J.trans φ.symm)
  have back {y : E} (hy : y ∈ interior (φ '' D)) : φ.symm y ∈ interior D := by
    rw [← φ.image_interior] at hy
    rcases hy with ⟨z,hz,rfl⟩
    simpa using hz
  have hit : H p ∈ interior D := back hjp
  have moves (x : E) (hx : x ∈ D) : H x = x ∨ H x ∈ interior D := by
    rcases hmove _ (mem_image_of_mem φ hx) with hf | hi
    · exact Or.inl ((congrArg φ.symm hf).trans (φ.symm_apply_apply _))
    · exact Or.inr (back hi)
  refine ⟨H,hφ.trans (hJ.trans hφ.homeomorph_symm),?_,hit,moves,?_,?_⟩
  · intro x hx
    have he : J (φ x) = φ x := hfix (fun hy => hx (φ.injective.mem_set_image.mp hy))
    exact (congrArg φ.symm he).trans (φ.symm_apply_apply x)
  · rintro _ ⟨x,hx,rfl⟩
    exact (moves x hx).elim (fun h => h.symm ▸ hx) (fun hi => interior_subset hi)
  · rintro ⟨z,hz,he⟩
    rcases moves z hz with hf | hi
    · have eq : z = p := hf.symm.trans he
      exact hp.2 ((eq ▸ hf) ▸ hit)
    · exact hp.2 (he ▸ hi)

def side (inside : Bool) (D : Set E) : Set E := if inside then interior D else Dᶜ

/-- Enlarge the specified open side locally. Every point already on that side
stays there, and the selected old frontier point enters the same side. -/
theorem absorb_point {D U : Set E} (hD : IsPLBall 3 D) {p : E} (hp : p ∈ frontier D)
    (hU : U ∈ 𝓝 p) (inside : Bool) :
    ∃ H : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧ EqOn H id Uᶜ ∧
      side inside D ⊆ side inside (H '' D) ∧ p ∈ side inside (H '' D) := by
  obtain ⟨J,hJ,hfix,hp',_,hsub,hout⟩ := inward_at hD hp hU
  cases inside with
  | false => exact ⟨J,hJ,hfix,compl_subset_compl.mpr hsub,hout⟩
  | true =>
    have hinc : D ⊆ J.symm '' D := by
      intro x hx
      exact ⟨J x,hsub (mem_image_of_mem J hx),J.symm_apply_apply x⟩
    refine ⟨J.symm,hJ.homeomorph_symm,(fun x hx => J.symm_apply_eq.mpr (hfix hx).symm),
      interior_mono hinc,?_⟩
    change p ∈ interior (J.symm '' D)
    rw [← J.symm.image_interior]
    exact ⟨J p,hp',J.symm_apply_apply p⟩

/-- Pay the global forward and inverse displacements of this modification
in the coordinates of the supplied incoming chart. -/
theorem paid_absorb_point {D U : Set E} (hD : IsPLBall 3 D) {p : E} (hp : p ∈ frontier D)
    (hU : U ∈ 𝓝 p) (inside : Bool) (G : E ≃ₜ E) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ H : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧ EqOn H id Uᶜ ∧
      side inside D ⊆ side inside (H '' D) ∧ p ∈ side inside (H '' D) ∧
      (∀ x, dist ((G.trans H) x) (G x) < α) ∧
      (∀ y, dist ((G.trans H).symm y) (G.symm y) < β) := by
  let V := U ∩ (ball p (α/2) ∩ (G.symm ⁻¹' ball (G.symm p) (β/2)))
  have hV : V ∈ 𝓝 p := Filter.inter_mem hU (Filter.inter_mem (ball_mem_nhds p (half_pos hα))
    (G.symm.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hβ))))
  obtain ⟨H,hH,hfix,hs,hp'⟩ := absorb_point hD hp hV inside
  have invfix : EqOn H.symm id Vᶜ := fun x hx => H.symm_apply_eq.mpr (hfix hx).symm
  refine ⟨H,hH,hfix.mono (compl_subset_compl.mpr inter_subset_left),hs,hp',?_,?_⟩
  · intro x
    change dist (H (G x)) (G x) < α
    by_cases hx : G x ∈ V
    · have hstay : H (G x) ∈ V := stays H hfix hx
      have ha : dist (H (G x)) p < α/2 := hstay.2.1
      have hb : dist (G x) p < α/2 := hx.2.1
      linarith [dist_triangle_right (H (G x)) (G x) p]
    · rw [hfix hx,id_eq,dist_self]; exact hα
  · intro y
    change dist (G.symm (H.symm y)) (G.symm y) < β
    by_cases hy : y ∈ V
    · have hstay : H.symm y ∈ V := stays H.symm invfix hy
      have ha : dist (G.symm (H.symm y)) (G.symm p) < β/2 := hstay.2.2
      have hb : dist (G.symm y) (G.symm p) < β/2 := hy.2.2
      linarith [dist_triangle_right (G.symm (H.symm y)) (G.symm y) (G.symm p)]
    · rw [invfix hy,id_eq,dist_self]; exact hβ

end RauzyN4.BingLocalSolidPush
