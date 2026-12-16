import RauzyN4.BingLocalizedClosedBall

/-!
If a uniform limit of ambient homeomorphisms separates the images of the
open unit ball and the unit sphere, its open-ball image is open. No
complementary component is selected. The localized-limit theorem then
applies with this image as its inside.
-/

noncomputable section

open Set Filter Topology Metric

namespace RauzyN4.BingUniformLimitOpenBallImage

open LocalizedTerminal

set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

theorem isOpen_limit_ball_image
    (f : ℕ → V ≃ₜ V) (F : V → V) (unif : TendstoUniformly (fun n x => f n x) F atTop)
    (sep : Disjoint (F '' ball (0 : V) 1) (F '' sphere (0 : V) 1)) :
    IsOpen (F '' ball (0 : V) 1) := by
  have cont : Continuous F :=
    unif.continuous (Eventually.of_forall fun n => (f n).continuous).frequently
  have closedWall : IsClosed (F '' sphere (0 : V) 1) :=
    ((isCompact_sphere (0 : V) 1).image cont).isClosed
  have closedImage : IsClosed (F '' closedBall (0 : V) 1) :=
    ((isCompact_closedBall (0 : V) 1).image cont).isClosed
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  have outside : F x ∈ (F '' sphere (0 : V) 1)ᶜ :=
    Set.disjoint_left.mp sep ⟨x,hx,rfl⟩
  obtain ⟨d,hd,emptyWall⟩ := Metric.isOpen_iff.mp closedWall.isOpen_compl (F x) outside
  have dpos : 0 < d/3 := by linarith
  have late : ∀ᶠ n : ℕ in atTop, ball (F x) (d/3) ⊆ f n '' ball (0 : V) 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp unif (d/3) dpos] with n near
    intro y hy
    refine ⟨(f n).symm y, mem_ball_zero_iff.mpr ?_, (f n).apply_symm_apply y⟩
    by_contra hn
    let p := fun z : V => ‖(f n).symm z‖
    have pc : Continuous p := (f n).symm.continuous.norm
    have fxin : f n x ∈ ball (F x) (d/3) := by
      rw [mem_ball, dist_comm]
      exact near x
    have start : p (f n x) ≤ 1 := by simpa [p] using (mem_ball_zero_iff.mp hx).le
    obtain ⟨z,hz,level⟩ := isPreconnected_ball.intermediate_value fxin hy pc.continuousOn
      (show (1 : ℝ) ∈ Icc (p (f n x)) (p y) from ⟨start, le_of_not_gt hn⟩)
    let u := (f n).symm z
    have onWall : F u ∈ F '' sphere (0 : V) 1 := ⟨u,mem_sphere_zero_iff_norm.mpr level,rfl⟩
    have dz : dist (F u) z < d/3 := by simpa [u] using near u
    have nearX : dist (F u) (F x) < d :=
      (dist_triangle _ z _).trans_lt (by linarith [mem_ball.mp hz])
    exact emptyWall (mem_ball.mpr nearX) onWall
  refine ⟨d/3,dpos,?_⟩
  intro y hy
  have hyclosed : y ∈ F '' closedBall (0 : V) 1 := by
    apply closedImage.closure_eq.subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn,near⟩ := (late.and (Metric.tendstoUniformly_iff.mp unif ε hε)).exists
    obtain ⟨z,hz,hzy⟩ := hn hy
    refine ⟨F z, ⟨z,ball_subset_closedBall hz,rfl⟩, ?_⟩
    rw [← hzy, dist_comm]
    exact near z
  obtain ⟨b,hb,rfl⟩ := hyclosed
  refine ⟨b,?_,rfl⟩
  by_contra hb'
  have onWall : F b ∈ F '' sphere (0 : V) 1 :=
    ⟨b,closedBall_sdiff_ball.subset ⟨hb,hb'⟩,rfl⟩
  exact emptyWall (ball_subset_ball (by linarith : d/3 ≤ d) hy) onWall

def canonicalBallApproximation
    (f : ℕ → V ≃ₜ V) (F : V → V) (unif : TendstoUniformly (fun n x => f n x) F atTop)
    (move : ∀ n, BoundedMove (f n))
    (sep : Disjoint (F '' ball (0 : V) 1) (F '' sphere (0 : V) 1)) :
    BallApproximation V where
  stages := f
  limit := F
  inside := F '' ball 0 1
  uniform := unif
  move := move
  isOpen_inside := isOpen_limit_ball_image f F unif sep
  cover := image_mono ball_subset_closedBall
  maps := fun x hx => ⟨x,hx,rfl⟩
  separate := fun x hx h => Set.disjoint_left.mp sep h ⟨x,hx,rfl⟩

/-- The output uses exactly the original limit on the whole original closed ball. -/
theorem closedBall_homeomorph_limit_image
    (f : ℕ → V ≃ₜ V) (F : V → V) (unif : TendstoUniformly (fun n x => f n x) F atTop)
    (move : ∀ n, BoundedMove (f n))
    (sep : Disjoint (F '' ball (0 : V) 1) (F '' sphere (0 : V) 1))
    (inj : InjOn F (sphere (0 : V) 1)) :
    Nonempty (closedBall (0 : V) 1 ≃ₜ F '' closedBall 0 1) :=
  (canonicalBallApproximation f F unif move sep).closed_ball_homeomorph_limit_image inj

end RauzyN4.BingUniformLimitOpenBallImage
