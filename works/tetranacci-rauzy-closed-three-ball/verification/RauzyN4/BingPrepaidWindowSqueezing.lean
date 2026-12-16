import DifferentialGeometry.Topology.PiecewiseLinear.RadialBandPush
import RauzyN4.BingSphereSideCalibration

/-! Shrink prescribed disjoint target balls after a sphere chart has been chosen.
The physical modification fixes the entire sphere. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingPrepaidWindowSqueezing

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem squeeze_zero {a s r R : ℝ} (ha : 0 < a) (has : a < s)
    (hsr : s < r) (hrR : r < R) :
    ∃ h : E ≃ₜ E, h 0 = 0 ∧ EqOn h id (ball (0 : E) R)ᶜ ∧
      MapsTo h (closedBall (0 : E) r) (closedBall (0 : E) s) := by
  let P : ℝ × E → ℝ := fun _ => r
  let Q : ℝ × E → ℝ := fun _ => s
  have hp : ∀ z, a < P z ∧ P z < R := fun _ => ⟨has.trans hsr,hrR⟩
  have hq : ∀ z, a < Q z ∧ Q z < R := fun _ => ⟨has,hsr.trans hrR⟩
  obtain ⟨σ,_,_,hσ⟩ := exists_radialBandPush_family ha
    (show Continuous P from continuous_const) (show Continuous Q from continuous_const) hp hq
  refine ⟨σ 0,?_,?_,?_⟩
  · rw [(hσ 0 0).1]
    exact radialBandPush_of_norm_le (fun _ => has.trans hsr) (by simpa using ha.le)
  · intro x hx
    rw [(hσ 0 x).1]
    exact radialBandPush_of_le_norm (fun _ => hrR)
      (le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h)))
  · intro x hx
    apply mem_closedBall_zero_iff.mpr
    rw [(hσ 0 x).1]
    exact norm_radialBandPush_le ha (fun _ => ⟨has.trans hsr,hrR⟩)
      (fun _ => ⟨has,hsr.trans hrR⟩) (mem_closedBall_zero_iff.mp hx)

theorem squeeze_closedBall (p : E) {r R ε : ℝ} (hr : 0 < r) (hrR : r < R)
    (hε : 0 < ε) : ∃ h : E ≃ₜ E, h p = p ∧ EqOn h id (ball p R)ᶜ ∧
      MapsTo h (closedBall p r) (ball p ε) := by
  let s := min r ε / 2
  have hs : 0 < s := half_pos (lt_min hr hε)
  have hsr : s < r := (half_lt_self (lt_min hr hε)).trans_le (min_le_left _ _)
  have hsε : s < ε := (half_lt_self (lt_min hr hε)).trans_le (min_le_right _ _)
  obtain ⟨w,hw,woff,wmap⟩ := squeeze_zero (E := E) (half_pos hs) (half_lt_self hs) hsr hrR
  let H := ((Homeomorph.subRight p).trans w).trans (Homeomorph.addRight p)
  have ev (x : E) : H x = w (x-p) + p := rfl
  refine ⟨H,?_,?_,?_⟩
  · simp [ev,hw]
  · intro x hx
    have hn : x - p ∉ ball (0:E) R := fun h =>
      hx (mem_ball.mpr ((dist_eq_norm x p).trans_lt (mem_ball_zero_iff.mp h)))
    change H x = x
    rw [ev,woff hn]
    exact sub_add_cancel x p
  · intro x hx
    have h0 : x-p ∈ closedBall (0:E) r :=
      mem_closedBall_zero_iff.mpr (by simpa only [mem_closedBall,dist_eq_norm] using hx)
    have hnorm := mem_closedBall_zero_iff.mp (wmap h0)
    change dist (H x) p < ε
    rw [ev,dist_eq_norm,add_sub_cancel_right]
    exact hnorm.trans_lt hsε

theorem preserves_window {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)
    {V : Set X} (fixed : EqOn h id Vᶜ) : MapsTo h V V := by
  intro x hx
  by_contra hn
  have he : h (h x) = h x := fixed hn
  apply hn
  rwa [h.injective he]

theorem compose_disjoint {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (V : ι → Set X) (u : ι → X ≃ₜ X) (hdis : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hfix : ∀ i, EqOn (u i) id (V i)ᶜ) :
    ∃ k : X ≃ₜ X, (∀ i, EqOn k (u i) (V i)) ∧ EqOn k id (⋃ i, V i)ᶜ := by
  classical
  have build (s : Finset ι) : ∃ k : X ≃ₜ X, (∀ i ∈ s, EqOn k (u i) (V i)) ∧
      ∀ x, (∀ i ∈ s, x ∉ V i) → k x = x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl X,by simp,fun _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨k,on,off⟩ := ih
      refine ⟨k.trans (u i),?_,?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with e | e
        · subst j
          have hxoff : ∀ j ∈ s, x ∉ V j := by
            intro j hj hxj
            have hne : i ≠ j := by intro eq; apply hi; simpa only [eq] using hj
            exact disjoint_left.mp (hdis hne) hx hxj
          change u i (k x) = u i x
          rw [off x hxoff]
        · have hne : j ≠ i := by intro eq; apply hi; simpa only [eq] using e
          change u i (k x) = u j x
          rw [on j e hx]
          exact hfix i (fun hy => disjoint_left.mp (hdis hne) ((preserves_window _ (hfix j)) hx) hy)
      · intro x hx
        change u i (k x) = x
        rw [off x (fun j hj => hx j (Finset.mem_insert_of_mem hj))]
        exact hfix i (hx i (Finset.mem_insert_self _ _))
  obtain ⟨k,on,off⟩ := build Finset.univ
  exact ⟨k,fun i => on i (Finset.mem_univ i),
    fun x hx => off x (fun i _ h => hx (mem_iUnion.mpr ⟨i,h⟩))⟩

structure Squeezes {ι : Type*} (T : Set E) (p : ι → E) (r R ε : ι → ℝ)
    (u : E ≃ₜ E) : Prop where
  fixed : EqOn u id T
  fixedInv : EqOn u.symm id T
  center : ∀ i, u (p i) = p i
  outside : EqOn u id (⋃ i, ball (p i) (R i))ᶜ
  outsideInv : EqOn u.symm id (⋃ i, ball (p i) (R i))ᶜ
  window : ∀ i, MapsTo u (ball (p i) (R i)) (ball (p i) (R i))
  windowInv : ∀ i, MapsTo u.symm (ball (p i) (R i)) (ball (p i) (R i))
  small : ∀ i, MapsTo u (closedBall (p i) (r i)) (ball (p i) (ε i))

theorem exists_prepaid_squeeze {ι : Type*} [Fintype ι] (T : Set E)
    (p : ι → E) (r R ε : ι → ℝ) (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    (hε : ∀ i, 0 < ε i) (hsep : Pairwise fun i j => Disjoint (ball (p i) (R i)) (ball (p j) (R j)))
    (hclear : ∀ i, Disjoint T (ball (p i) (R i))) :
    ∃ u : E ≃ₜ E, Squeezes T p r R ε u := by
  classical
  let V (i : ι) := ball (p i) (R i)
  choose h ctr off small using fun i => squeeze_closedBall (p i) (hr i) (hrR i) (hε i)
  obtain ⟨u,hon,hout⟩ := compose_disjoint V h hsep off
  have invfix (x : E) (hx : x ∉ ⋃ i, V i) : u.symm x = x := by
    apply u.injective
    exact (u.apply_symm_apply x).trans (hout hx).symm
  have sep {x : E} (hx : x ∈ T) : x ∉ ⋃ i, V i := by
    intro ex
    obtain ⟨i,hi⟩ := mem_iUnion.mp ex
    exact disjoint_left.mp (hclear i) hx hi
  have keep (i : ι) : MapsTo u (V i) (V i) := by
    intro x hx
    rw [hon i hx]
    exact preserves_window _ (off i) hx
  have invkeep (i : ι) : MapsTo u.symm (V i) (V i) := by
    intro x hx
    let y := (h i).symm x
    have hy : y ∈ V i := by
      by_contra hn
      have he : h i y = y := off i hn
      have hxy : h i y = x := (h i).apply_symm_apply x
      exact hn (by rw [← he,hxy]; exact hx)
    have he : u y = x := (hon i hy).trans ((h i).apply_symm_apply x)
    have he' : u.symm x = y := by rw [← he,u.symm_apply_apply]
    rwa [he']
  refine ⟨u,⟨fun x hx => hout (sep hx),fun x hx => invfix x (sep hx),?_,hout,invfix,keep,invkeep,?_⟩⟩
  · intro i
    exact (hon i (mem_ball_self ((hr i).trans (hrR i)))).trans (ctr i)
  · intro i x hx
    rw [hon i (closedBall_subset_ball (hrR i) hx)]
    exact small i hx

omit [NormedSpace ℝ E] in
theorem Squeezes.step_bounds {ι : Type*} {T : Set E} {p : ι → E} {r R ε : ι → ℝ}
    {u : E ≃ₜ E} (h : Squeezes T p r R ε u) (G : E ≃ₜ E) {α β : ℝ}
    (ha : 0 < α) (hb : 0 < β)
    (diam : ∀ i, ∀ x ∈ ball (p i) (R i), ∀ y ∈ ball (p i) (R i), dist x y < α)
    (inverseDiam : ∀ i, ∀ x ∈ ball (p i) (R i), ∀ y ∈ ball (p i) (R i),
      dist (G.symm x) (G.symm y) < β) :
    (∀ x, dist ((G.trans u.symm) x) (G x) < α) ∧
    ∀ x, dist ((G.trans u.symm).symm x) (G.symm x) < β := by
  constructor
  · intro x
    change dist (u.symm (G x)) (G x) < α
    by_cases hx : G x ∈ ⋃ i, ball (p i) (R i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact diam i _ (h.windowInv i hi) _ hi
    · rw [h.outsideInv hx, id_eq, dist_self]
      exact ha
  · intro x
    change dist (G.symm (u x)) (G.symm x) < β
    by_cases hx : x ∈ ⋃ i, ball (p i) (R i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact inverseDiam i _ (h.window i hi) _ hi
    · rw [h.outside hx, id_eq, dist_self]
      exact hb

/-- Calibrated inverse values at the centers extend to the prescribed whole input balls.
The sphere chart is preserved pointwise on its source sphere. -/
theorem exists_prepaid_inverse_windows {ι : Type*} [Fintype ι] (G : E ≃ₜ E) (A : Set E)
    (p q : ι → E) (r R b : ι → ℝ) (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    (near : ∀ i, dist (G.symm (p i)) (q i) < b i)
    (hsep : Pairwise fun i j => Disjoint (ball (p i) (R i)) (ball (p j) (R j)))
    (hclear : ∀ i, Disjoint (G '' A) (ball (p i) (R i))) :
    ∃ (ε : ι → ℝ) (u : E ≃ₜ E), (∀ i, 0 < ε i) ∧ Squeezes (G '' A) p r R ε u ∧
      EqOn (G.trans u.symm) G A ∧ (∀ i, (G.trans u.symm).symm (p i) = G.symm (p i)) ∧
      ∀ i, MapsTo (G.trans u.symm).symm (closedBall (p i) (r i)) (ball (q i) (b i)) := by
  have disk (i : ι) : ∃ δ > 0, MapsTo G.symm (ball (p i) δ) (ball (q i) (b i)) := by
    exact Metric.mem_nhds_iff.mp ((isOpen_ball.preimage G.symm.continuous).mem_nhds
      (show p i ∈ G.symm ⁻¹' ball (q i) (b i) from near i))
  choose ε hε map using disk
  obtain ⟨u,hu⟩ := exists_prepaid_squeeze (G '' A) p r R ε hr hrR hε hsep hclear
  refine ⟨ε,u,hε,hu,?_,?_,fun i => (map i).comp (hu.small i)⟩
  · intro x hx
    exact hu.fixedInv (mem_image_of_mem G hx)
  · intro i
    exact congrArg G.symm (hu.center i)

/-- A chart on a terminal sphere supplies all hypotheses about its own sphere
in this assertion. Both ambient changes keep its whole parametrization there. -/
theorem exists_prepaid_from_uncalibrated {ι : Type*} [Fintype ι]
    (G : BingCompatibleBoundaryRefinement.E ≃ₜ BingCompatibleBoundaryRefinement.E)
    (p q : ι → BingCompatibleBoundaryRefinement.E) (r R : ι → ℝ) {b : ℝ} (hb : 0 < b)
    (hp : Function.Injective p) (hq : ∀ i, q i ∈ BingCompatibleBoundaryRefinement.A)
    (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    (hsep : Pairwise fun i j => Disjoint (ball (p i) (R i)) (ball (p j) (R j)))
    (hclear : ∀ i, Disjoint (G '' BingCompatibleBoundaryRefinement.A) (ball (p i) (R i))) :
    ∃ J K : BingCompatibleBoundaryRefinement.E ≃ₜ BingCompatibleBoundaryRefinement.E,
      EqOn J G BingCompatibleBoundaryRefinement.A ∧
      EqOn K G BingCompatibleBoundaryRefinement.A ∧
      (∀ i, dist (J.symm (p i)) (q i) < b) ∧
      (∀ i, K.symm (p i) = J.symm (p i)) ∧
      ∀ i, MapsTo K.symm (closedBall (p i) (r i)) (ball (q i) b) := by
  let A := BingCompatibleBoundaryRefinement.A
  have avoid (i : ι) : G.symm (p i) ∉ A := by
    intro hx
    have hpT : p i ∈ G '' A := ⟨G.symm (p i),hx,G.apply_symm_apply _⟩
    exact disjoint_left.mp (hclear i) hpT (mem_ball_self ((hr i).trans (hrR i)))
  obtain ⟨g,hg,hn⟩ := BingSphereSideCalibration.exists_fixed_sphere_finite_recenter
    (fun i => G.symm (p i)) q (G.symm.injective.comp hp) avoid hq hb
  let J := g.symm.trans G
  have fixed : EqOn J G A := by
    intro x hx
    have he : g.symm x = x := g.injective ((g.apply_symm_apply x).trans (hg hx).symm)
    exact congrArg G he
  have image_eq : J '' A = G '' A := fixed.image_eq
  have near (i : ι) : dist (J.symm (p i)) (q i) < b := hn i
  have clear (i : ι) : Disjoint (J '' A) (ball (p i) (R i)) := image_eq ▸ hclear i
  obtain ⟨_,u,_,_,hK,hc,hmap⟩ := exists_prepaid_inverse_windows J A p q r R
    (fun _ => b) hr hrR near hsep clear
  exact ⟨J,J.trans u.symm,fixed,hK.trans fixed,near,hc,hmap⟩

end RauzyN4.BingPrepaidWindowSqueezing
