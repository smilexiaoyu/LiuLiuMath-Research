import RauzyN4.BingActualBridgeAndInside
import DifferentialGeometry.Topology.PiecewiseLinear.MapApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.AmbientExtension

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped NNReal

namespace RauzyN4.BingParametrizedPLAdvance

open BingOriginalSphereRetraction R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

private theorem choose_step (k M α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ t ∈ Ioo (0:ℝ) 1, t*k < 1 ∧ t*M < α ∧ t*M < δ := by
  let K := max 1 (max k M)
  let b := min 1 (min α δ)
  have hK : 1 ≤ K := le_max_left _ _
  have hk : k ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hM : M ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hb : 0 < b := lt_min zero_lt_one (lt_min hα hδ)
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbα : b ≤ α := (min_le_right _ _).trans (min_le_left _ _)
  have hbδ : b ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  let t := b/(2*K)
  have hKp : 0 < K := by linarith
  have ht : 0 < t := div_pos hb (mul_pos (by norm_num) hKp)
  have hscale : t*K = b/2 := by dsimp [t]; field_simp
  have h1 : t ≤ t*K := by simpa using mul_le_mul_of_nonneg_left hK ht.le
  refine ⟨t, ⟨ht, by linarith⟩, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hk ht.le]
  · linarith [mul_le_mul_of_nonneg_left hM ht.le]
  · linarith [mul_le_mul_of_nonneg_left hM ht.le]

private theorem stays {N : Set E} (H : E ≃ₜ E) (hfix : EqOn H id Nᶜ) :
    MapsTo H N N := by
  intro x hx
  by_contra h
  have h' : H (H x) = H x := hfix h
  have heq : H x = x := H.injective h'
  exact h (heq.symm ▸ hx)

/-- A genuine small ambient PL change which simultaneously reduces the error at
every old parameter. The inverse budget is charged after the incoming ambient
map, on the whole space. The uniform gain is positive and depends on this stage. -/
theorem advance_towards {P O : Set E} (hP : IsPolyhedron P) (hO : IsOpen O) (hPO : P ⊆ O)
    (f : E → E) (hf : ContinuousOn f P) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ x ∈ P, γ ≤ dist x (f x)) (G : E ≃ₜ E) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (H : E ≃ₜ E) (b : ℝ), 0 < b ∧ IsPLHomeomorphOn H univ univ ∧ EqOn H id Oᶜ ∧
      (∀ x : E, dist (H x) x < α) ∧
      (∀ y : E, dist ((G.trans H).symm y) (G.symm y) < β) ∧
      ∀ x ∈ P, dist (H x) (f x) + b ≤ dist x (f x) := by
  classical
  obtain ⟨N,hN,hPN,hNO⟩ := exists_isPolyhedron_neighborhood hP.isCompact hO hPO
  obtain ⟨l,hl,hlnear⟩ := exists_isPiecewiseAffineOn_dist_lt hP hP.isCompact
    (hf.sub continuousOn_id) (ε := γ/2) (by positivity)
  obtain ⟨V,k,hV,hlip,heq,hzero,_⟩ := hl.exists_lipschitz_extension_of_eq_zero hP hN
    (fun _ hx => (hx.2 (hPN hx.1)).elim)
  obtain ⟨M,hM⟩ := hN.isCompact.bddAbove_image (continuous_norm.comp hlip.continuous).continuousOn
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hN.isCompact.uniformContinuousOn_of_continuous G.symm.continuous.continuousOn) β hβ
  obtain ⟨t,ht,hk,hα',hδ'⟩ := choose_step k M α δ hα hδ
  let tk : ℝ≥0 := ⟨t,ht.1.le⟩
  have hpl : IsPiecewiseAffineOn (fun x => t • V x) univ :=
    hV.affine_comp (t • (LinearMap.id : E →ₗ[ℝ] E)).toAffineMap
  have hlip' : LipschitzWith (tk*k) (fun x => t • V x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht.1]
    change _ ≤ (t*(k:ℝ))*_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip.dist_le_mul _ _) ht.1.le
  have hh := isPLHomeomorphOn_id_add_of_lipschitz hpl hlip' (show tk*k < 1 from hk)
  let H := (Homeomorph.Set.univ E).symm.trans (hh.homeomorph.trans (Homeomorph.Set.univ E))
  have hval (x : E) : H x = x + t • V x := rfl
  have hfix : EqOn H id Nᶜ := by intro x hx; simp [hval,hzero hx]
  have hmove (x : E) : dist (H x) x < α ∧ dist (H x) x < δ := by
    by_cases hx : x ∈ N
    · have hdist : dist (H x) x = t*‖V x‖ := by
        rw [hval,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
      have hbound := mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hx)) ht.1.le
      exact ⟨hdist.trans_lt (lt_of_le_of_lt hbound hα'), hdist.trans_lt (lt_of_le_of_lt hbound hδ')⟩
    · simp only [hfix hx, id_eq, dist_self]
      exact ⟨hα,hδ⟩
  refine ⟨H,t*(γ/2),mul_pos ht.1 (by positivity),hh,
    hfix.mono (compl_subset_compl.mpr hNO),fun x => (hmove x).1,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := H.surjective y
    change dist (G.symm (H.symm (H x))) (G.symm (H x)) < β
    rw [H.symm_apply_apply]
    by_cases hx : x ∈ N
    · exact hmod x hx _ (stays H hfix hx) ((dist_comm x (H x)).trans_lt (hmove x).2)
    · rw [hfix hx,id_eq,dist_self]; exact hβ
  · intro x hx
    have he : dist (V x) (f x - x) < γ/2 := (heq hx) ▸ hlnear x hx
    let u := x + t • (f x - x)
    have herr : dist (H x) u < t*(γ/2) := by
      rw [hval,show u = _ from rfl,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht.1]
      exact mul_lt_mul_of_pos_left he ht.1
    have hid : u - f x = (1-t) • (x - f x) := by dsimp [u]; module
    have htarget : dist u (f x) = (1-t)*dist x (f x) := by
      rw [dist_eq_norm,hid,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht.2),dist_eq_norm]
    have htri := dist_triangle (H x) u (f x)
    rw [htarget] at htri
    nlinarith only [htri,herr,mul_le_mul_of_nonneg_left (hgap x hx) ht.1.le]

/-- Keep an arbitrary compact inner core and the existing outer precision open set.
The true new parametrization is the old ambient chart followed by one PL homeomorphism. -/
theorem actual_parameter_advance {D C V : Set E} (hD : IsPLBall 3 D)
    (hDU : D ⊆ euclideanInside) (hC : IsCompact C) (hCD : C ⊆ interior D)
    (hV : IsOpen V) (hPV : frontier D ⊆ V) (G : E ≃ₜ E)
    (hG : G '' sphere (0:E) 1 = frontier D) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (H : E ≃ₜ E) (b : ℝ), 0 < b ∧ IsPLHomeomorphOn H univ univ ∧
      EqOn H id ((euclideanInside ∩ V) \ C)ᶜ ∧ IsPLBall 3 (H '' D) ∧
      C ⊆ interior (H '' D) ∧ H '' D ⊆ euclideanInside ∧ frontier (H '' D) ⊆ V ∧
      (G.trans H) '' sphere (0:E) 1 = frontier (H '' D) ∧
      (∀ x : E, dist ((G.trans H) x) (G x) < α) ∧
      (∀ y : E, dist ((G.trans H).symm y) (G.symm y) < β) ∧
      ∀ p : S2, dist ((G.trans H) p.val) (e p) + b ≤ dist (G p.val) (e p) := by
  classical
  let g := (G.image (sphere (0:E) 1)).trans (Homeomorph.setCongr hG)
  let f (x : E) := if hx : x ∈ frontier D then e (g.symm ⟨x,hx⟩) else x
  have hf : ContinuousOn f (frontier D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (frontier D).domRestrict f = fun x : frontier D => e (g.symm x) := by
      funext x; simp [f,Set.domRestrict,x.property]
    rw [heq]
    exact e.continuous.comp g.symm.continuous
  obtain ⟨γ,hγ,hbuf⟩ := hD.isPolyhedron.isCompact.exists_cthickening_subset_open euclideanInside_isOpen hDU
  have gap (x : E) (hx : x ∈ frontier D) : γ ≤ dist x (f x) := by
    by_contra! hsmall
    have hfx : f x ∈ euclideanInside := hbuf (mem_cthickening_of_dist_le _ _ _ _
      (hD.isPolyhedron.isClosed.frontier_subset hx) ((dist_comm _ _).trans_le hsmall.le))
    have hbd : f x ∈ euclideanBoundary := by
      rw [← boundaryEmbedding_range,show f x = e (g.symm ⟨x,hx⟩) by simp [f,hx]]
      exact mem_range_self _
    exact actualComplementPair.left_subset_compl hfx hbd
  let O := (euclideanInside ∩ V) \ C
  have hO : IsOpen O := (euclideanInside_isOpen.inter hV).sdiff hC.isClosed
  have hPO : frontier D ⊆ O := fun x hx =>
    ⟨⟨hDU (hD.isPolyhedron.isClosed.frontier_subset hx), hPV hx⟩,
      fun hxC => hx.2 (hCD hxC)⟩
  obtain ⟨H,b,hb,hpl,hfix,hm,hi,hl⟩ := advance_towards hD.isPolyhedron.frontier
    hO hPO f hf hγ gap G hα hβ
  have hOU : O ⊆ euclideanInside := fun x hx => hx.1.1
  have hOV : O ⊆ V := fun x hx => hx.1.2
  have hT : IsPLBall 3 (H '' D) := by
    obtain ⟨d,hd⟩ := hD
    exact ⟨_,hd.trans (hpl.restrict (show IsPolyhedron D from (show IsPLBall 3 D from ⟨_,hd⟩).isPolyhedron)
      (subset_univ _))⟩
  have hfront : (G.trans H) '' sphere (0:E) 1 = frontier (H '' D) := by
    change (H ∘ G) '' _ = _
    rw [Set.image_comp, hG, H.image_frontier]
  refine ⟨H,b,hb,hpl,hfix,hT,?_,?_,?_,hfront,fun x => hm (G x),hi,?_⟩
  · intro x hx
    rw [← H.image_interior]
    exact ⟨x,hCD hx,hfix (show x ∈ Oᶜ from fun h => h.2 hx)⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact stays H (hfix.mono (compl_subset_compl.mpr hOU)) (hDU hx)
  · rw [← H.image_frontier]
    rintro _ ⟨x,hx,rfl⟩
    exact stays H (hfix.mono (compl_subset_compl.mpr hOV)) (hPV hx)
  · intro p
    have hx : G p.val ∈ frontier D := hG.subset (mem_image_of_mem _ p.property)
    have hparam : g p = ⟨G p.val,hx⟩ := rfl
    have hfx : f (G p.val) = e p := by
      simp only [f, dif_pos hx, ← hparam, g.symm_apply_apply]
    simpa only [hfx, Homeomorph.trans_apply] using hl _ hx

end RauzyN4.BingParametrizedPLAdvance
