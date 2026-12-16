import RauzyN4.FrozenGlobalComplementULCGoal

/-! Actual Euclidean local-to-global extension. Neither the existence of a
completion nor the general closed-surface group principle is asserted here. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.GlobalComplementULC
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open EndImageFillingGoal UniformBoundaryFillingGoal GlobalComplementULCGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Every literal side is contained in the original full complement. -/
theorem side_subset_complement (inside : Bool) :
    openSide inside ⊆ euclideanBoundaryᶜ := by
  cases inside with
  | false => exact actualComplementPair.right_subset_compl
  | true => exact actualComplementPair.left_subset_compl

/-- A connected image cannot change original side without hitting the original
boundary. The side is fixed by an actual point, not chosen by a new label. -/
theorem preconnected_subset_same_side {A : Set Space3}
    (hA : IsPreconnected A) (hAc : A ⊆ euclideanBoundaryᶜ)
    (inside : Bool) {x : Space3} (hx : x ∈ A) (hxs : x ∈ openSide inside) :
    A ⊆ openSide inside := by
  rcases actualComplementPair.subset_left_or_subset_right hA hAc with hi | ho
  · cases inside with
    | false => exact (Set.disjoint_left.mp euclideanInside_disjoint_outside (hi hx) hxs).elim
    | true => exact hi
  · cases inside with
    | false => exact ho
    | true => exact (Set.disjoint_left.mp euclideanInside_disjoint_outside hxs (ho hx)).elim

/-- An ambient ball disjoint from the actual boundary stays entirely in its
center's original side. This applies equally far out in the unbounded side. -/
theorem ball_subset_same_side (inside : Bool) (x : Space3) {r : ℝ}
    (hr : 0 < r) (hx : x ∈ openSide inside)
    (havoid : Metric.ball x r ⊆ euclideanBoundaryᶜ) :
    Metric.ball x r ⊆ openSide inside :=
  preconnected_subset_same_side (convex_ball x r).isPreconnected havoid
    inside (Metric.mem_ball_self hr) hx

/-- The actual circle extends in any convex ambient ball containing its range.
No new boundary parameterization is introduced. -/
theorem exact_ball_filling (x : Space3) {r : ℝ} (hr : 0 < r)
    (f : C(PathDisk.Sphere, Space3)) (hf : range f ⊆ Metric.ball x r) :
    ∃ F : C(PathDisk.Disk, Space3),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ Metric.ball x r := by
  let B : Set Space3 := Metric.ball x r
  let : ContractibleSpace B :=
    (convex_ball x r).contractibleSpace ⟨x,Metric.mem_ball_self hr⟩
  let fB : C(PathDisk.Sphere, B) :=
    ⟨fun z => ⟨f z,hf (mem_range_self z)⟩,f.continuous.subtype_mk _⟩
  have hn : fB.Nullhomotopic := by
    simpa using (id_nullhomotopic B).comp_left fB
  obtain ⟨FB,hFB⟩ := exists_continuous_closedBall_of_nullhomotopic hn
  let F := (⟨Subtype.val,continuous_subtype_val⟩ : C(B,Space3)).comp FB
  refine ⟨F,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    exact congrArg (fun k : C(PathDisk.Sphere,B) => (k z).val) hFB
  · rintro z ⟨w,rfl⟩
    exact (FB w).property

/-- The near-boundary and boundary-free cases use a SINGLE radius, fixed
before every center, every side and every continuous circle map. -/
theorem boundary_to_side_balls (h : UniformOriginalBoundaryFilling) :
    UniformSideBallFilling := by
  intro epsilon hepsilon
  obtain ⟨d,hd,hde,hfill⟩ := h (epsilon / 4) (by positivity)
  refine ⟨d / 4,by positivity,by linarith,?_⟩
  intro inside x hx f hf
  by_cases hnear : ∃ p : Space3, p ∈ euclideanBoundary ∧ dist x p < d / 2
  · obtain ⟨p,hp,hxp⟩ := hnear
    have hfp : range f ⊆ openSide inside ∩ Metric.ball p d := by
      intro z hz
      have hh := hf hz
      refine ⟨hh.1,Metric.mem_ball.mpr ?_⟩
      have hzx := Metric.mem_ball.mp hh.2
      have htri := dist_triangle z x p
      linarith
    obtain ⟨F,htrace,hF⟩ := hfill inside p hp f hfp
    refine ⟨F,htrace,?_⟩
    intro z hz
    have hh := hF hz
    refine ⟨hh.1,Metric.mem_ball.mpr ?_⟩
    have hzp := Metric.mem_ball.mp hh.2
    have hpx : dist p x < d / 2 := by rwa [dist_comm]
    have htri := dist_triangle z p x
    linarith
  · have havoid : Metric.ball x (d / 2) ⊆ euclideanBoundaryᶜ := by
      intro z hz hzb
      apply hnear
      exact ⟨z,hzb,by simpa only [dist_comm] using (Metric.mem_ball.mp hz)⟩
    have hball := ball_subset_same_side inside x (half_pos hd) hx havoid
    have hfr : range f ⊆ Metric.ball x (d / 2) := by
      intro z hz
      exact Metric.ball_subset_ball (by linarith : d / 4 ≤ d / 2) (hf hz).2
    obtain ⟨F,htrace,hF⟩ := exact_ball_filling x (half_pos hd) f hfr
    exact ⟨F,htrace,fun z hz =>
      ⟨hball (hF hz),Metric.ball_subset_ball (by linarith : d / 2 ≤ epsilon) (hF hz)⟩⟩


/-- Connectedness of the domain is proved from the actual circle model. -/
theorem circle_range_preconnected (f : C(PathDisk.Sphere,Space3)) :
    IsPreconnected (range f) := by
  let : ConnectedSpace PathDisk.Sphere :=
    PathDisk.sphereCircle.connectedSpace_iff.mpr inferInstance
  exact isPreconnected_range f.continuous

theorem disk_range_preconnected (F : C(PathDisk.Disk,Space3)) :
    IsPreconnected (range F) := by
  let : ContractibleSpace PathDisk.Disk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace
      ⟨0,Metric.mem_closedBall.mpr (by simp)⟩
  exact isPreconnected_range F.continuous

/-- Compactness is used explicitly: real-valued diameter alone would not
control distances for an unbounded set. -/
theorem circle_dist_le_diam (f : C(PathDisk.Sphere,Space3))
    (z w : PathDisk.Sphere) : dist (f z) (f w) ≤ Metric.diam (range f) :=
  Metric.dist_le_diam_of_mem (isCompact_range f.continuous).isBounded
    (mem_range_self z) (mem_range_self w)

theorem disk_dist_le_diam (F : C(PathDisk.Disk,Space3))
    (z w : PathDisk.Disk) : dist (F z) (F w) ≤ Metric.diam (range F) :=
  Metric.dist_le_diam_of_mem (isCompact_range F.continuous).isBounded
    (mem_range_self z) (mem_range_self w)

/-- Uniform side-ball filling implies genuine small DIAMETER filling on
both components of the entire complement, including the unbounded component. -/
theorem side_balls_to_complement (h : UniformSideBallFilling) :
    OriginalComplementOneULC := by
  intro epsilon hepsilon
  obtain ⟨d,hd,hde,hfill⟩ := h (epsilon / 4) (by positivity)
  refine ⟨d,hd,by linarith,?_⟩
  intro f hfc hdf
  have hs : ∃ inside : Bool, range f ⊆ openSide inside := by
    rcases actualComplementPair.subset_left_or_subset_right
      (circle_range_preconnected f) hfc with hi | ho
    · exact ⟨true,hi⟩
    · exact ⟨false,ho⟩
  obtain ⟨inside,hfs⟩ := hs
  let a := f (PathDisk.boundaryPoint 0)
  have hfa : range f ⊆ openSide inside ∩ Metric.ball a d := by
    rintro z ⟨w,rfl⟩
    exact ⟨hfs (mem_range_self w),Metric.mem_ball.mpr
      ((circle_dist_le_diam f w (PathDisk.boundaryPoint 0)).trans_lt hdf)⟩
  obtain ⟨F,htrace,hF⟩ := hfill inside a
    (hfs (mem_range_self (PathDisk.boundaryPoint 0))) f hfa
  refine ⟨F,htrace,(fun z hz => side_subset_complement inside (hF hz).1),?_⟩
  have hb : range F ⊆ Metric.closedBall a (epsilon / 4) :=
    fun z hz => Metric.ball_subset_closedBall (hF hz).2
  have he := Metric.diam_le_of_subset_closedBall
    (by positivity : 0 ≤ epsilon / 4) hb
  linarith

/-- The disk cannot leave the side selected by the original circle anchor.
The whole original boundary trace, not an unbased free homotopy, supplies it. -/
theorem exact_filling_stays_in_side (inside : Bool)
    (f : C(PathDisk.Sphere,Space3)) (F : C(PathDisk.Disk,Space3))
    (hf : range f ⊆ openSide inside)
    (htrace : F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f)
    (hFc : range F ⊆ euclideanBoundaryᶜ) : range F ⊆ openSide inside := by
  let z := PathDisk.boundaryPoint 0
  let w : PathDisk.Disk := ContinuousMap.inclusion Metric.sphere_subset_closedBall z
  have hw : F w = f z := congrArg (fun g : C(PathDisk.Sphere,Space3) => g z) htrace
  apply preconnected_subset_same_side (disk_range_preconnected F) hFc inside
    (mem_range_self w)
  rw [hw]
  exact hf (mem_range_self z)

/-- The global small-diameter clause conversely supplies the exact original
boundary-centered M1, without an assumed side for the filling. -/
theorem complement_to_original_M1 (h : OriginalComplementOneULC) :
    OriginalTwoSidedM1 := by
  intro inside p hp epsilon hepsilon
  obtain ⟨d,hd,hde,hfill⟩ := h (epsilon / 2) (half_pos hepsilon)
  refine ⟨d / 4,by positivity,by linarith,?_⟩
  intro f hf
  have hfc : range f ⊆ euclideanBoundaryᶜ :=
    fun z hz => side_subset_complement inside (hf hz).1
  have hdf : Metric.diam (range f) < d := by
    have hb : range f ⊆ Metric.closedBall p (d / 4) :=
      fun z hz => Metric.ball_subset_closedBall (hf hz).2
    have he := Metric.diam_le_of_subset_closedBall (by positivity : 0 ≤ d / 4) hb
    linarith
  obtain ⟨F,htrace,hFc,hFd⟩ := hfill f hfc hdf
  have hside := exact_filling_stays_in_side inside f F (fun z hz => (hf hz).1)
    htrace hFc
  let z := PathDisk.boundaryPoint 0
  let w : PathDisk.Disk := ContinuousMap.inclusion Metric.sphere_subset_closedBall z
  have hw : F w = f z := congrArg (fun g : C(PathDisk.Sphere,Space3) => g z) htrace
  refine ⟨F,htrace,?_⟩
  rintro y ⟨v,rfl⟩
  refine ⟨hside (mem_range_self v),Metric.mem_ball.mpr ?_⟩
  have hdist : dist (F v) (F w) < epsilon / 2 :=
    (disk_dist_le_diam F v w).trans_lt hFd
  have hfp : dist (f z) p < d / 4 := Metric.mem_ball.mp (hf (mem_range_self z)).2
  have htri := dist_triangle (F v) (F w) p
  rw [hw] at htri
  rw [hw] at hdist
  linarith

/-- Exact equivalence; this removes the metric globalization gap, NOT the
unresolved compactification or actual-surface group theorem. -/
theorem original_frozen_goal : FrozenGlobalComplementULCGoal := by
  constructor
  · intro hm
    exact side_balls_to_complement
      (boundary_to_side_balls (UniformOriginalBoundaryFilling.original_frozen_goal hm))
  · exact complement_to_original_M1

theorem original_complement_of_two_obligations
    (ht : CapTreeCompletion.TerminalCompletion)
    (hs : OriginalM1TwoObligationsGoal.ClosedSurfaceGroupPrinciple) :
    OriginalComplementOneULC :=
  original_frozen_goal.mp (OriginalM1TwoObligations.original_frozen_goal ht hs)


/-- The alternative recognition input consumes the already accepted all-genus
algebra. It is an explicit hypothesis, not replaced by a model detector. -/
theorem original_complement_of_presentations
    (ht : CapTreeCompletion.TerminalCompletion)
    (hp : OriginalSurfaceModelGoal.ClosedSurfacePresentationPrinciple) :
    OriginalComplementOneULC :=
  original_complement_of_two_obligations ht
    (OriginalSurfaceModelDetection.closed_surface_group_of_presentations hp)

/-- Semantic guard: arbitrarily close points on opposite sides have NO path
in the complement. Thus the proved 1-dimensional circle clause must not be
misreported as a 0-ULC assertion for the disconnected union of both sides. -/
theorem arbitrarily_close_opposite_sides_no_path (p : Space3)
    (hp : p ∈ euclideanBoundary) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ a b : Space3,
      a ∈ euclideanInside ∩ Metric.ball p epsilon ∧
      b ∈ euclideanOutside ∩ Metric.ball p epsilon ∧
      dist a b < epsilon ∧
      ¬ ∃ gamma : C(unitInterval,Space3),
        range gamma ⊆ euclideanBoundaryᶜ ∧ gamma 0 = a ∧ gamma 1 = b := by
  have he : 0 < epsilon / 4 := by positivity
  obtain ⟨a,ha,hai⟩ := mem_closure_iff.mp (boundary_subset_closureInside hp)
    (Metric.ball p (epsilon / 4)) Metric.isOpen_ball (Metric.mem_ball_self he)
  obtain ⟨b,hb,hbo⟩ := mem_closure_iff.mp (boundary_subset_closureOutside hp)
    (Metric.ball p (epsilon / 4)) Metric.isOpen_ball (Metric.mem_ball_self he)
  have hle : epsilon / 4 ≤ epsilon := by linarith
  refine ⟨a,b,⟨hai,Metric.ball_subset_ball hle ha⟩,
    ⟨hbo,Metric.ball_subset_ball hle hb⟩,?_,?_⟩
  · have ha' := Metric.mem_ball.mp ha
    have hb' := Metric.mem_ball.mp hb
    have ht := dist_triangle_right a b p
    linarith
  · rintro ⟨gamma,hg,h0,h1⟩
    have hi : gamma 0 ∈ openSide true := by
      change gamma 0 ∈ euclideanInside
      rw [h0]
      exact hai
    have hs := preconnected_subset_same_side (isPreconnected_range gamma.continuous)
      hg true (mem_range_self 0) hi
    have hb' := hs (mem_range_self 1)
    change gamma 1 ∈ euclideanInside at hb'
    rw [h1] at hb'
    exact Set.disjoint_left.mp euclideanInside_disjoint_outside hb' hbo

end RauzyN4.GlobalComplementULC
