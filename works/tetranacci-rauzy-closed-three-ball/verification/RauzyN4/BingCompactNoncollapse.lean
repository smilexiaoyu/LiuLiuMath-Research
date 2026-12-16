import RauzyN4.BingProgressGeometryBundle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingCompactNoncollapse
open BingOriginalSphereRetraction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Fixing the physical exterior in inverse coordinates determines the
common source compactum, the two exterior maps and membership in every
finite-stage image. -/
theorem finite_localization (G : ℕ → E ≃ₜ E) (K : Set E)
    (fixed : ∀ n, EqOn (G n).symm (G 0).symm Kᶜ) :
    (∀ n, EqOn (G n) (G 0) ((G 0) ⁻¹' K)ᶜ) ∧
    (∀ n x, G n x ∈ K ↔ G 0 x ∈ K) := by
  have forward (n : ℕ) : EqOn (G n) (G 0) ((G 0) ⁻¹' K)ᶜ := by
    intro x hx
    have h : (G n).symm (G 0 x) = x := (fixed n hx).trans ((G 0).symm_apply_apply x)
    exact (congrArg (G n) h.symm).trans ((G n).apply_symm_apply _)
  refine ⟨forward,?_⟩
  intro n x
  constructor
  · intro hx
    by_contra h
    exact h (forward n h ▸ hx)
  · intro hx
    by_contra h
    have eq : (G 0).symm (G n x) = x := (fixed n h).symm.trans ((G n).symm_apply_apply x)
    have eq' : G n x = G 0 x := ((G 0).apply_symm_apply _).symm.trans (congrArg (G 0) eq)
    exact h (eq'.symm ▸ hx)

/-- The forward limit maps the common source compact set exactly onto the
physical compact set, is proper, and is onto on all of Euclidean space.
Injectivity and inverse convergence are not hypotheses of this result. -/
theorem localized_forward_limit (G : ℕ → E ≃ₜ E) {K : Set E} (hK : IsCompact K)
    (fixed : ∀ n, EqOn (G n).symm (G 0).symm Kᶜ) {F : E → E}
    (lim : TendstoUniformly (fun n => (G n : E → E)) F atTop) :
    EqOn F (G 0) ((G 0) ⁻¹' K)ᶜ ∧ F '' ((G 0) ⁻¹' K) = K ∧
      Function.Surjective F ∧ IsProperMap F := by
  let S := (G 0) ⁻¹' K
  have hS : IsCompact S := (G 0).isCompact_preimage.mpr hK
  have cont := lim.continuous (Frequently.of_forall fun n => (G n).continuous)
  obtain ⟨out,membership⟩ := finite_localization G K fixed
  have fixF : EqOn F (G 0) Sᶜ := by
    intro x hx
    exact tendsto_nhds_unique (lim.tendsto_at x)
      (tendsto_const_nhds.congr (fun n => (out n hx).symm))
  have imageEq : F '' S = K := by
    apply Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      exact hK.isClosed.mem_of_tendsto (lim.tendsto_at x)
        (Eventually.of_forall (fun n => (membership n x).mpr hx))
    · intro y hy
      have hclosed : IsClosed (F '' S) := (hS.image cont).isClosed
      rw [← hclosed.closure_eq]
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n,close⟩ := (Metric.tendstoUniformly_iff.mp lim ε hε).exists
      let x := (G n).symm y
      have hxy : G n x = y := (G n).apply_symm_apply y
      have xs : x ∈ S := (membership n x).mp (hxy.symm ▸ hy)
      exact ⟨F x,mem_image_of_mem F xs,(dist_comm y (F x)).trans_lt (hxy ▸ close x)⟩
  have onto : Function.Surjective F := by
    intro y
    by_cases hy : y ∈ K
    · obtain ⟨x,_,hx⟩ := imageEq.symm.subset hy
      exact ⟨x,hx⟩
    · let x := (G 0).symm y
      have hxy : G 0 x = y := (G 0).apply_symm_apply y
      exact ⟨x,(fixF (show x ∉ S from fun hx => hy (hxy ▸ hx))).trans hxy⟩
  have atInf : (G 0 : E → E) =ᶠ[cocompact E] F := by
    filter_upwards [hS.compl_mem_cocompact] with x hx
    exact (fixF hx).symm
  exact ⟨fixF,imageEq,onto,isProperMap_iff_tendsto_cocompact.mpr
    ⟨cont,(G 0).isClosedEmbedding.tendsto_cocompact.congr' atInf⟩⟩

/-- Injectivity on the common source compactum suffices. The neighborhoods
on opposite sides of its boundary are already compatible because the
limit maps the compactum into K and its exterior onto the exterior of K.
The same inverse charts then converge uniformly on all of Euclidean space. -/
theorem ambient_limit_of_compact_injective (G : ℕ → E ≃ₜ E) {K : Set E}
    (hK : IsCompact K) (fixed : ∀ n, EqOn (G n).symm (G 0).symm Kᶜ)
    {F : E → E} (lim : TendstoUniformly (fun n => (G n : E → E)) F atTop)
    (inj : InjOn F ((G 0) ⁻¹' K)) :
    ∃ H : E ≃ₜ E, (H : E → E) = F ∧
      EqOn H (G 0) ((G 0) ⁻¹' K)ᶜ ∧ EqOn H.symm (G 0).symm Kᶜ ∧
      H '' ((G 0) ⁻¹' K) = K ∧
      TendstoUniformly (fun n => ((G n).symm : E → E)) H.symm atTop := by
  let S := (G 0) ⁻¹' K
  obtain ⟨out,himage,onto,proper⟩ := localized_forward_limit G hK fixed lim
  have memF (x : E) : F x ∈ K ↔ x ∈ S := by
    constructor
    · intro hx
      by_contra ho
      exact ho (show G 0 x ∈ K from out ho ▸ hx)
    · intro hx
      exact himage.subset (mem_image_of_mem F hx)
  have allInj : Function.Injective F := by
    intro x z eq
    by_cases hx : x ∈ S
    · exact inj hx ((memF z).mp (eq ▸ (memF x).mpr hx)) eq
    · have hz : z ∉ S := fun h => hx ((memF x).mp (eq.symm ▸ (memF z).mpr h))
      exact (G 0).injective ((out hx).symm.trans (eq.trans (out hz)))
  let eqv := Equiv.ofBijective F ⟨allInj,onto⟩
  let H := eqv.toHomeomorphOfContinuousClosed proper.continuous proper.isClosedMap
  have invOut : EqOn H.symm (G 0).symm Kᶜ := by
    intro y hy
    apply H.symm_apply_eq.mpr
    have hx : (G 0).symm y ∉ S := fun h => hy ((G 0).apply_symm_apply y ▸ h)
    exact ((out hx).trans ((G 0).apply_symm_apply y)).symm
  refine ⟨H,rfl,out,invOut,himage,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨d,hd,mod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous H.symm.continuous.continuousOn) ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp lim d hd] with n hn y
  by_cases hy : y ∈ K
  · let x := (G n).symm y
    have hxy : G n x = y := (G n).apply_symm_apply y
    have xs : x ∈ S := ((finite_localization G K fixed).2 n x).mp (hxy.symm ▸ hy)
    have close : dist y (H x) < d := (dist_comm ..).trans_lt (hxy ▸ hn x)
    have bound := mod y hy (H x) ((memF x).mpr xs) close
    simpa only [H.symm_apply_apply] using bound
  · rw [invOut hy,fixed n hy,dist_self]
    exact hε

/-- One ambient homeomorphism supplies the open and closed standard balls
in the same finite-stage chart. -/
theorem standard_balls_at_stage (L : E ≃ₜ E) (q : E) {r : ℝ} (hr : 0 < r) :
    ∃ J : E ≃ₜ E, J '' ball (0:E) 1 = L ⁻¹' ball q r ∧
      J '' closedBall (0:E) 1 = L ⁻¹' closedBall q r := by
  let A : E ≃ₜ E := (Homeomorph.smulOfNeZero r hr.ne').trans (IsometryEquiv.vaddConst q).toHomeomorph
  have openBall : A '' ball (0:E) 1 = ball q r := by
    change (IsometryEquiv.vaddConst q) ∘ (r • ·) '' ball (0:E) 1 = ball q r
    rw [image_comp,image_smul,smul_unitBall hr.ne',IsometryEquiv.image_ball]
    simp [abs_of_pos hr]
  have closed : A '' closedBall (0:E) 1 = closedBall q r := by
    rw [← closure_ball (0:E) one_ne_zero,A.image_closure,openBall,closure_ball q hr.ne']
  refine ⟨A.trans L.symm,?_,?_⟩
  · change (L.symm ∘ A) '' _ = _
    rw [image_comp,openBall,L.image_symm]
  · change (L.symm ∘ A) '' _ = _
    rw [image_comp,closed,L.image_symm]

/-- Every fiber has an ambient closed three-ball neighborhood basis before
assuming any injectivity. Given an open neighborhood, all sufficiently
late inverse charts pull the same physical ball into it and contain the
entire fiber in the corresponding open ball. Its physical radius can be
required in advance to be below any positive cap. -/
theorem compact_fiber_ball_basis (G : ℕ → E ≃ₜ E) {K : Set E} (hK : IsCompact K)
    (fixed : ∀ n, EqOn (G n).symm (G 0).symm Kᶜ) {F : E → E}
    (lim : TendstoUniformly (fun n => (G n : E → E)) F atTop) (q : E) :
    (F ⁻¹' {q}).Nonempty ∧ IsCompact (F ⁻¹' {q}) ∧
      ∀ (U : Set E), IsOpen U → F ⁻¹' {q} ⊆ U → ∀ σ > 0, ∃ r > 0, r < σ ∧
        ∀ᶠ n in atTop, F ⁻¹' {q} ⊆ (G n) ⁻¹' ball q r ∧
          (G n) ⁻¹' closedBall q r ⊆ U ∧
          ∃ J : E ≃ₜ E, J '' ball (0:E) 1 = (G n) ⁻¹' ball q r ∧
            J '' closedBall (0:E) 1 = (G n) ⁻¹' closedBall q r := by
  obtain ⟨_,_,surj,proper⟩ := localized_forward_limit G hK fixed lim
  obtain ⟨x,hx⟩ := surj q
  refine ⟨⟨x,show F x ∈ ({q} : Set E) from hx⟩,proper.isCompact_preimage isCompact_singleton,?_⟩
  intro U hU contains σ hσ
  have away : q ∉ F '' Uᶜ := by
    rintro ⟨z,hz,he⟩
    exact hz (contains (show z ∈ F ⁻¹' ({q}:Set E) from he))
  obtain ⟨b,hb,room⟩ := Metric.mem_nhds_iff.mp
    (((proper.isClosedMap _ hU.isClosed_compl).isOpen_compl).mem_nhds away)
  let r := min (b/3) (σ/2)
  have hr : 0 < r := lt_min (by positivity) (half_pos hσ)
  have rb : r ≤ b/3 := min_le_left .. 
  refine ⟨r,hr,(min_le_right ..).trans_lt (half_lt_self hσ),?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp lim r hr] with n close
  refine ⟨?_,?_,standard_balls_at_stage (G n) q hr⟩
  · intro z hz
    have eq : F z = q := hz
    change dist (G n z) q < r
    rw [← eq,dist_comm]
    exact close z
  · intro z hz
    by_contra outside
    have bound : dist (G n z) q ≤ r := hz
    have inside : F z ∈ ball q b := mem_ball.mpr ((dist_triangle _ (G n z) q).trans_lt (by
      linarith only [rb,hb,bound,close z]))
    exact room inside ⟨z,outside,rfl⟩

/-- A common subsequence meets two independent lists of prescribed
positive increment budgets. The indices are chosen from the original
sequence, and both estimates hold throughout the whole ambient space. -/
theorem paid_subsequence (G : ℕ → E ≃ₜ E) (H : E ≃ₜ E)
    (fw : TendstoUniformly (fun n => (G n : E → E)) H atTop)
    (iv : TendstoUniformly (fun n => ((G n).symm : E → E)) H.symm atTop)
    (α β : ℕ → ℝ) (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n x, dist (G (φ n) x) (G (φ (n+1)) x) < α n) ∧
      (∀ n y, dist ((G (φ n)).symm y) ((G (φ (n+1))).symm y) < β n) := by
  have both (k : ℕ) : ∃ m : ℕ, ∀ n ≥ m,
      (∀ x, dist (H x) (G n x) < α k/2) ∧
      (∀ y, dist (H.symm y) ((G n).symm y) < β k/2) :=
    eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp fw _ (half_pos (hα k))).and
      (Metric.tendstoUniformly_iff.mp iv _ (half_pos (hβ k))))
  choose m hm using both
  let φ : ℕ → ℕ := Nat.rec (m 0) (fun k prev => max (prev+1) (m (k+1)))
  have mφ (k : ℕ) : m k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ n => exact le_max_right .. 
  have asc (k : ℕ) : φ k < φ (k+1) := (Nat.lt_succ_self _).trans_le (le_max_left ..)
  refine ⟨φ,strictMono_nat_of_lt_succ asc,?_,?_⟩
  · intro k x
    have a₀ := (hm k (φ k) (mφ k)).1 x
    have a₁ := (hm k (φ (k+1)) ((mφ k).trans (asc k).le)).1 x
    exact (dist_triangle_left _ _ (H x)).trans_lt (by linarith only [a₀,a₁])
  · intro k y
    have b₀ := (hm k (φ k) (mφ k)).2 y
    have b₁ := (hm k (φ (k+1)) ((mφ k).trans (asc k).le)).2 y
    exact (dist_triangle_left _ _ (H.symm y)).trans_lt (by linarith only [b₀,b₁])

/-- The two geometric scales can be chosen independently. -/
theorem geometric_subsequence (G : ℕ → E ≃ₜ E) (H : E ≃ₜ E)
    (fw : TendstoUniformly (fun n => (G n : E → E)) H atTop)
    (iv : TendstoUniformly (fun n => ((G n).symm : E → E)) H.symm atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Summable (fun k : ℕ => A*(1/2:ℝ)^k) ∧ Summable (fun k : ℕ => B*(1/2:ℝ)^k) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ k x, dist (G (φ k) x) (G (φ (k+1)) x) < A*(1/2:ℝ)^k) ∧
        (∀ k y, dist ((G (φ k)).symm y) ((G (φ (k+1))).symm y) < B*(1/2:ℝ)^k) :=
  ⟨summable_geometric_two.mul_left A,summable_geometric_two.mul_left B,
    paid_subsequence G H fw iv _ _ (fun k => mul_pos hA (pow_pos (by norm_num) k))
      (fun k => mul_pos hB (pow_pos (by norm_num) k))⟩

/-- Every prescribed source separation eventually has a positive image
separation on every subsequent actual chart, uniformly in the two points. -/
def EventuallySeparates (G : ℕ → E ≃ₜ E) (S : Set E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S, ∀ z ∈ S,
    ε ≤ dist x z → δ ≤ dist (G n x) (G n z)

/-- A finite-scale uniform separation condition on the compact source
set is equivalent to injectivity of the forward limit there. Exterior
points require no independent test. -/
theorem compact_injective_iff_eventuallySeparates (G : ℕ → E ≃ₜ E) {K : Set E}
    (hK : IsCompact K) (fixed : ∀ n, EqOn (G n).symm (G 0).symm Kᶜ)
    {F : E → E} (lim : TendstoUniformly (fun n => (G n : E → E)) F atTop) :
    InjOn F ((G 0) ⁻¹' K) ↔ EventuallySeparates G ((G 0) ⁻¹' K) := by
  constructor
  · intro inj ε hε
    obtain ⟨H,eq,_,_,imageK,_⟩ := ambient_limit_of_compact_injective G hK fixed lim inj
    have hlim : TendstoUniformly (fun n => (G n : E → E)) H atTop := eq.symm ▸ lim
    obtain ⟨d,hd,mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous H.symm.continuous.continuousOn) ε hε
    obtain ⟨N,close⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hlim (d/4) (by positivity))
    refine ⟨d/4,by positivity,N,?_⟩
    intro n hn x hx z hz large
    by_contra! small
    have bound : dist (H x) (H z) < d := by
      have a₀ := close n hn x
      have a₁ := close n hn z
      have t₀ := dist_triangle (H x) (G n x) (H z)
      have t₁ := dist_triangle_right (G n x) (H z) (G n z)
      linarith only [t₀,t₁,small,hd,a₀,a₁]
    have h := mod _ (imageK.subset (mem_image_of_mem H hx)) _
      (imageK.subset (mem_image_of_mem H hz)) bound
    rw [H.symm_apply_apply,H.symm_apply_apply] at h
    exact (not_lt_of_ge large) h
  · intro sep x hx z hz eq
    by_contra ne
    obtain ⟨δ,hδ,N,lower⟩ := sep (dist x z) (dist_pos.mpr ne)
    have hd := (lim.tendsto_at x).dist (lim.tendsto_at z)
    rw [eq,dist_self] at hd
    obtain ⟨M,upper⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds hδ))
    let n := max N M
    exact (not_lt_of_ge (lower n (le_max_left ..) x hx z hz le_rfl))
      (upper n (le_max_right ..))

/-- Failure of uniform late separation gives two fixed distinct source
points. The distance of their actual images tends to zero along the
entire sequence and their forward limit values coincide. -/
theorem fixed_collapsing_pair (G : ℕ → E ≃ₜ E) {K : Set E}
    (hK : IsCompact K) (fixed : ∀ n, EqOn (G n).symm (G 0).symm Kᶜ)
    {F : E → E} (lim : TendstoUniformly (fun n => (G n : E → E)) F atTop)
    (fails : ¬ EventuallySeparates G ((G 0) ⁻¹' K)) :
    ∃ x ∈ (G 0) ⁻¹' K, ∃ z ∈ (G 0) ⁻¹' K, 0 < dist x z ∧ F x = F z ∧
      Tendsto (fun n => dist (G n x) (G n z)) atTop (𝓝 0) := by
  have notInj := (compact_injective_iff_eventuallySeparates G hK fixed lim).not.mpr fails
  unfold InjOn at notInj
  push Not at notInj
  obtain ⟨x,hx,z,hz,eq,ne⟩ := notInj
  have hd := (lim.tendsto_at x).dist (lim.tendsto_at z)
  rw [eq,dist_self] at hd
  exact ⟨x,hx,z,hz,dist_pos.mpr ne,eq,hd⟩

/-- Compact-source injectivity is equivalent to an actual strictly
increasing subsequence with the two prescribed geometric rates. The
reverse direction identifies its two-sided homeomorphic limit with the
given forward limit of the complete sequence. -/
theorem compact_injective_iff_geometric_subsequence (G : ℕ → E ≃ₜ E) {K : Set E}
    (hK : IsCompact K) (fixed : ∀ n, EqOn (G n).symm (G 0).symm Kᶜ)
    {F : E → E} (lim : TendstoUniformly (fun n => (G n : E → E)) F atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    InjOn F ((G 0) ⁻¹' K) ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ k x, dist (G (φ k) x) (G (φ (k+1)) x) < A*(1/2:ℝ)^k) ∧
      (∀ k y, dist ((G (φ k)).symm y) ((G (φ (k+1))).symm y) < B*(1/2:ℝ)^k) := by
  constructor
  · intro inj
    obtain ⟨H,eq,_,_,_,inv⟩ := ambient_limit_of_compact_injective G hK fixed lim inj
    exact (geometric_subsequence G H (eq.symm ▸ lim) inv hA hB).2.2
  · rintro ⟨φ,asc,fw,iv⟩
    let α (k : ℕ) := A*(1/2:ℝ)^k
    let β (k : ℕ) := B*(1/2:ℝ)^k
    have sa : Summable α := summable_geometric_two.mul_left A
    have sb : Summable β := summable_geometric_two.mul_left B
    obtain ⟨H,hF,_,_⟩ := BingAmbientLimit.exists_homeomorph_of_summable_control
      (fun k => G (φ k)) (fun k => α k + β k) (sa.add sb)
      (fun k x => (fw k x).le.trans (le_add_of_nonneg_right (dist_nonneg.trans (iv k 0).le)))
      (fun k y => (iv k y).le.trans (le_add_of_nonneg_left (dist_nonneg.trans (fw k 0).le)))
    have eq (x : E) : H x = F x :=
      tendsto_nhds_unique (hF.tendsto_at x) ((lim.tendsto_at x).comp asc.tendsto_atTop)
    intro x _ z _ hxz
    exact H.injective ((eq x).trans (hxz.trans (eq z).symm))

end RauzyN4.BingCompactNoncollapse
