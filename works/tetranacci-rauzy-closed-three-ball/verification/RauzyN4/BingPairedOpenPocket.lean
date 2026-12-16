import RauzyN4.BingRenewableCaptureBundle
import RauzyN4.BingBridgeEndpointDisks
import DifferentialGeometry.Topology.PiecewiseLinear.AmbientPointMove

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPairedOpenPocket
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingLocalSolidPush BingBridgeEndpointDisks R148ActualEuclideanBoundarySphere
open scoped unitInterval

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000

/-- A true attachment disk at a point of the actual incoming frontier. -/
theorem frontier_disk {a : E} (s : Stage {a} univ) {x : E}
    (hx : x ∈ frontier s.carrier) {W : Set E} (hW : W ∈ 𝓝 x) :
    ∃ A : EndpointDisk (frontier s.carrier) x, A.disk ⊆ W := by
  let P := frontier s.carrier
  have hP : IsPLSphere 2 P := s.pl.isPLSphere_frontier
  obtain ⟨K,hKfin,hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK := IsPLSphere.isCombinatorialManifold (n := 1) (K := K) (hKP.symm ▸ hP)
  obtain ⟨A,hA,hsub,hnhds⟩ := hK.exists_isPLBall_subset_of_mem_nhds (hKP.symm ▸ hx) hW
  rw [hKP] at hsub hnhds
  obtain ⟨g,hg⟩ := hA
  exact ⟨⟨A,g,hg,hsub.trans inter_subset_left,hx,hnhds⟩,hsub.trans inter_subset_right⟩

/-- The exact work region is measured both physically and in the actual
incoming source coordinates. Each of the bounds charges a whole supported
ambient change, regardless of how many supported operations it comprises. -/
theorem supported_pair_bill (G P : E ≃ₜ E) {W : Set E} (fix : EqOn P id Wᶜ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, dist x y < α)
    (hi : ∀ x ∈ W, ∀ y ∈ W, dist (G.symm x) (G.symm y) < β) :
    (∀ z, dist ((G.trans P) z) (G z) < α) ∧
      ∀ y, dist ((G.trans P).symm y) (G.symm y) < β := by
  have invfix : EqOn P.symm id Wᶜ := fun y hy => P.symm_apply_eq.mpr (fix hy).symm
  constructor
  · intro x
    change dist (P (G x)) (G x) < α
    by_cases h : G x ∈ W
    · exact hf _ (stays P fix h) _ h
    · rw [fix h,id_eq,dist_self]
      exact hα
  · intro y
    change dist (G.symm (P.symm y)) (G.symm y) < β
    by_cases h : y ∈ W
    · exact hi _ (stays P.symm invfix h) _ h
    · rw [invfix h,id_eq,dist_self]
      exact hβ

/-- Both useful support sizes of this specific chart are simultaneous. Its
open physical ball can be chosen inside any previously specified open room. -/
theorem choose_work_ball (G : E ≃ₜ E) {x : E} {V : Set E}
    (hx : V ∈ 𝓝 x) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ r > 0, ball x r ⊆ V ∧ diam (ball x r) < α ∧
      diam (G.symm '' ball x r) < β ∧
      (∀ u ∈ ball x r, ∀ v ∈ ball x r, dist u v < α) ∧
      ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist (G.symm u) (G.symm v) < β := by
  have hb₄ : 0 < β/4 := by positivity
  have hn : G.symm ⁻¹' ball (G.symm x) (β/4) ∈ 𝓝 x :=
    G.symm.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (G.symm x) hb₄)
  obtain ⟨r₀,hr₀,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hx hn)
  let r := min r₀ (α/4)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hsub' : ball x r ⊆ V ∩ G.symm ⁻¹' ball (G.symm x) (β/4) :=
    (ball_subset_ball (min_le_left r₀ (α/4))).trans hsub
  have hrα : r ≤ α/4 := min_le_right ..
  have hpre : G.symm '' ball x r ⊆ closedBall (G.symm x) (β/4) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ball_subset_closedBall ((hsub' hz).2)
  have hb : diam (ball x r) < α :=
    (diam_le_of_subset_closedBall hr.le ball_subset_closedBall).trans_lt (by linarith)
  have hi : diam (G.symm '' ball x r) < β :=
    (diam_le_of_subset_closedBall (show 0 ≤ β/4 by positivity) hpre).trans_lt (by linarith)
  refine ⟨r,hr,hsub'.trans inter_subset_left,hb,hi,?_,?_⟩
  · intro u hu v hv
    exact (dist_triangle_right u v x).trans_lt (by linarith [mem_ball.mp hu,mem_ball.mp hv])
  · intro u hu v hv
    have hu' : dist (G.symm u) (G.symm x) < β/4 := (hsub' hu).2
    have hv' : dist (G.symm v) (G.symm x) < β/4 := (hsub' hv).2
    exact (dist_triangle_right (G.symm u) (G.symm v) (G.symm x)).trans_lt (by linarith)

/-- A short initial ray gives access to an open connected part of the old
exterior. First enlarge the true solid at the ray's foot. Then drag a point
of its newly acquired interior to the prescribed destination, fixing the
whole old solid during the drag. The same drag produces an embedded PL arc
with exactly one point on the old solid. -/
theorem capture_from_ray {a : E} (s : Stage {a} univ) {W V : Set E}
    (hW : IsOpen W)
    (hV : IsOpen V) (hconn : IsPreconnected V) (hVW : V ⊆ W \ s.carrier)
    {x q : E} (hx : x ∈ frontier s.carrier) (hxW : x ∈ W) (hq : q ∈ V)
    (v : E) (hv : v ≠ 0) (ray : ∀ t ∈ Ioc (0:ℝ) 1, x+t • v ∈ V) :
    ∃ (P : E ≃ₜ E) (g : ℝ → E) (A : EndpointDisk (frontier s.carrier) x),
      IsPLHomeomorphOn P univ univ ∧ EqOn P id Wᶜ ∧
      s.carrier ⊆ P '' s.carrier ∧ q ∈ interior (P '' s.carrier) ∧
      IsPLHomeomorphOn g (Icc 0 1) (g '' Icc 0 1) ∧
      g 0 = x ∧ g 1 = q ∧ g '' Icc 0 1 ⊆ W ∧
      (g '' Icc 0 1) ∩ s.carrier = {x} ∧ A.disk ⊆ W ∧ x ∈ A.relativeInterior := by
  obtain ⟨A,hAW⟩ := frontier_disk s hx (hW.mem_nhds hxW)
  obtain ⟨H,hH,hfixH,hHx,_,hHD,_⟩ := inward_at s.pl hx (hW.mem_nhds hxW)
  let P₀ := H.symm
  have hP₀ : IsPLHomeomorphOn P₀ univ univ := hH.homeomorph_symm
  have hfix : EqOn P₀ id Wᶜ := fun z hz => H.symm_apply_eq.mpr (hfixH hz).symm
  have hmono : s.carrier ⊆ P₀ '' s.carrier := fun z hz => ⟨H z,hHD (mem_image_of_mem _ hz),H.symm_apply_apply z⟩
  have hxi' : x ∈ interior (P₀ '' s.carrier) := by
    rw [← P₀.image_interior]
    exact ⟨H x,hHx,H.symm_apply_apply x⟩
  have hline : Continuous (fun t : ℝ => x+t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have hzero : (0:ℝ) ∈ (fun t : ℝ => x+t • v) ⁻¹' interior (P₀ '' s.carrier) := by
    simpa using hxi'
  obtain ⟨r,hr,hrI⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_interior.preimage hline).mem_nhds hzero)
  let t := min (r/2) 1
  have ht : 0 < t := lt_min (half_pos hr) one_pos
  have ht₁ : t ≤ 1 := min_le_right ..
  have htR : t < r := (min_le_left ..).trans_lt (half_lt_self hr)
  let y := x+t • v
  have hyV : y ∈ V := ray t ⟨ht,ht₁⟩
  have hyI : y ∈ interior (P₀ '' s.carrier) := hrI (mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs, abs_of_pos ht] using htR))
  obtain ⟨P₁,hP₁,hfix₁,hPq⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl hV hconn hyV hq
  let P := P₀.trans P₁
  have hP : IsPLHomeomorphOn P univ univ := hP₀.trans hP₁
  have hPfix : EqOn P id Wᶜ := by
    intro z hz
    change P₁ (P₀ z) = z
    have hh : P₀ z = z := hfix hz
    rw [hh]
    exact hfix₁ (fun h => hz (hVW h).1)
  have oldfix : EqOn P₁ id s.carrier := fun z hz => hfix₁ (fun hz' => (hVW hz').2 hz)
  have hold : s.carrier ⊆ P '' s.carrier := by
    intro z hz
    obtain ⟨u,hu,he⟩ := hmono hz
    exact ⟨u,hu,(congrArg P₁ he).trans (oldfix hz)⟩
  have hqI : q ∈ interior (P '' s.carrier) := by
    change q ∈ interior ((P₁ ∘ P₀) '' s.carrier)
    rw [image_comp,← P₁.image_interior]
    exact ⟨y,hyI,hPq⟩
  let L : ℝ →ᵃ[ℝ] E :=
    (LinearMap.toSpanSingleton ℝ E (t • v)).toAffineMap + AffineMap.const ℝ ℝ x
  have hL (z : ℝ) : L z = x+(z*t) • v := by
    change z • (t • v) + x = _
    rw [smul_smul,add_comm]
  have hinj : Function.Injective L := by
    intro z w he
    rw [hL,hL] at he
    have hh := (smul_left_injective ℝ hv) (add_left_cancel he)
    exact mul_right_cancel₀ ht.ne' hh
  have hpoly := (isPLBall_Icc (by norm_num : (0:ℝ) < 1)).isPolyhedron
  have hhL : IsPLHomeomorphOn L (Icc (0:ℝ) 1) (L '' Icc 0 1) := by
    exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
      ((isPiecewiseAffineOn_of_affine L isOpen_univ).mono_of_isPolyhedron hpoly (subset_univ _))
      hinj.injOn.bijOn_image
  have hLs (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : L u ∈ V := by
    rw [hL]
    exact ray _ ⟨mul_pos hu.1 ht,(mul_le_mul_of_nonneg_right hu.2 ht.le).trans (by simpa using ht₁)⟩
  let g : ℝ → E := P₁ ∘ L
  have hg : IsPLHomeomorphOn g (Icc 0 1) (g '' Icc 0 1) := by
    have hrest := hP₁.restrict (hhL.isPiecewiseAffineOn.isPolyhedron_image hpoly) (subset_univ _)
    simpa only [g,image_comp] using hhL.trans hrest
  have hL0 : L 0 = x := by simp [hL]
  have hL1 : L 1 = y := by simp [hL,y]
  have hxD := s.pl.isPolyhedron.isClosed.frontier_subset hx
  have g0 : g 0 = x := by
    change P₁ (L 0) = x
    rw [hL0]
    exact oldfix hxD
  have g1 : g 1 = q := by
    change P₁ (L 1) = q
    rwa [hL1]
  have gOutside (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : g u ∈ W \ s.carrier :=
    hVW (stays P₁ hfix₁ (hLs u hu))
  have gW : g '' Icc 0 1 ⊆ W := by
    rintro _ ⟨u,hu,rfl⟩
    rcases hu.1.eq_or_lt with equ | pos
    · simpa only [← equ,g0] using hxW
    · exact (gOutside u ⟨pos,hu.2⟩).1
  have meets : (g '' Icc 0 1) ∩ s.carrier = {x} := by
    ext z
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hz⟩
      rcases hu.1.eq_or_lt with equ | pos
      · simp only [← equ,g0,mem_singleton_iff]
      · exact ((gOutside u ⟨pos,hu.2⟩).2 hz).elim
    · rintro rfl
      exact ⟨⟨0,by norm_num,g0⟩,hxD⟩
  exact ⟨P,g,A,hP,hPfix,hold,hqI,hg,g0,g1,gW,meets,hAW,A.center_mem_relativeInterior⟩

end RauzyN4.BingPairedOpenPocket

