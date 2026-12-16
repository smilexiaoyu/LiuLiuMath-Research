import RauzyN4.BingPLSphereAmbientApproximants
import DifferentialGeometry.Topology.DiscreteNeighborhoods
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Euclidean balls around a finite set of boundary marks, with a single
radius and diameter control in the ambient and inverse coordinates. -/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingAdaptiveTwoCoordinateWindows

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)

/-- Each mark is the centre of its open ball, and the diameter bounds hold
throughout the closure of that same ball. -/
structure TwoCoordinateWindows {B : Set E} {k : ℕ} (H : E ≃ₜ E) (p : Fin k → B)
    (ε r : ℝ) : Prop where
  radius_pos : 0 < r
  radius_lt : r < ε
  disjoint_closures : Pairwise fun i j =>
    Disjoint (closure (ball (p i : E) r)) (closure (ball (p j : E) r))
  pair_control : ∀ i, ∀ x ∈ closure (ball (p i : E) r), ∀ y ∈ closure (ball (p i : E) r),
    dist x y < ε ∧ dist (H.symm x) (H.symm y) < ε

private theorem dist_lt_of_half_ball (x y z : E) (ε : ℝ)
    (hx : dist x z < ε/2) (hy : dist y z < ε/2) : dist x y < ε := by
  have ht := dist_triangle x z y
  rw [dist_comm z y] at ht
  linarith

/-- Shrink the disjoint closed balls from `DiscreteNeighborhoods` to a common
radius after imposing both coordinate neighborhoods. -/
theorem exists_two_coordinate_windows {B : Set E} {k : ℕ} (H : E ≃ₜ E)
    (p : Fin k → B) (hp : Function.Injective p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, TwoCoordinateWindows H p ε r := by
  classical
  let q (i : Fin k) : E := p i
  let N (i : Fin k) := ball (q i) (ε/2) ∩ H.symm ⁻¹' ball (H.symm (q i)) (ε/2)
  have hinj : Function.Injective q := Subtype.val_injective.comp hp
  have hN (i : Fin k) : N i ∈ 𝓝 (q i) := by
    have hopen : IsOpen (N i) :=
      (isOpen_ball : IsOpen (ball (q i) (ε/2))).inter
        ((isOpen_ball : IsOpen (ball (H.symm (q i)) (ε/2))).preimage H.symm.continuous)
    apply hopen.mem_nhds
    change dist (q i) (q i) < ε/2 ∧ dist (H.symm (q i)) (H.symm (q i)) < ε/2
    simpa only [dist_self] using And.intro (half_pos hε) (half_pos hε)
  obtain ⟨R, hR, hdis⟩ := Metric.exists_pairwise_disjoint_closedBall_of_isDiscrete
    hinj (Set.finite_range q).isDiscrete hN (δ := fun _ => ε) (fun _ => hε)
  let s := insert (ε/2) (Finset.univ.image R)
  have hs : s.Nonempty := ⟨ε/2, Finset.mem_insert_self _ _⟩
  let r := s.min' hs
  have hr : 0 < r := by
    have hm : r ∈ s := s.min'_mem hs
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact half_pos hε
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rw [← hi]
      exact (hR i).1
  have hrε : r < ε :=
    lt_of_le_of_lt (s.min'_le (ε/2) (Finset.mem_insert_self _ _)) (half_lt_self hε)
  have hrR (i : Fin k) : r ≤ R i :=
    s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem R (Finset.mem_univ i)))
  have hcl (i : Fin k) : closure (ball (q i) r) ⊆ closedBall (q i) (R i) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (hrR i))
  refine ⟨r, hr, hrε, ?_, ?_⟩
  · intro i j hij
    exact (hdis hij).mono (hcl i) (hcl j)
  · intro i x hx y hy
    have hxN : x ∈ N i := (hR i).2.2 (hcl i hx)
    have hyN : y ∈ N i := (hR i).2.2 (hcl i hy)
    change dist x (q i) < ε/2 ∧ dist (H.symm x) (H.symm (q i)) < ε/2 at hxN
    change dist y (q i) < ε/2 ∧ dist (H.symm y) (H.symm (q i)) < ε/2 at hyN
    exact ⟨dist_lt_of_half_ball x y (q i) ε hxN.1 hyN.1,
      dist_lt_of_half_ball (H.symm x) (H.symm y) (H.symm (q i)) ε hxN.2 hyN.2⟩

section Sections

variable {B : Set E} {k : ℕ} {H : E ≃ₜ E} {p : Fin k → B} {ε r : ℝ}

theorem TwoCoordinateWindows.pair_control_of_mem (w : TwoCoordinateWindows H p ε r)
    (i : Fin k) {x y : E} (hx : x ∈ ball (p i : E) r) (hy : y ∈ ball (p i : E) r) :
    dist x y < ε ∧ dist (H.symm x) (H.symm y) < ε :=
  w.pair_control i x (subset_closure hx) y (subset_closure hy)

/-- The one directed estimate from the boundary to `T` selects distinct
points of `T`, one in each prescribed window. -/
theorem TwoCoordinateWindows.exists_marked_section (w : TwoCoordinateWindows H p ε r)
    {T : Set E} (hnear : ∀ b ∈ B, ∃ x ∈ T, dist b x < r) :
    ∃ q : Fin k → T, Function.Injective q ∧ ∀ i, (q i : E) ∈ ball (p i : E) r := by
  classical
  have point (i : Fin k) : ∃ x : T, (x : E) ∈ ball (p i : E) r := by
    obtain ⟨x, hx, hdist⟩ := hnear _ (p i).property
    refine ⟨⟨x, hx⟩, ?_⟩
    change dist x (p i : E) < r
    rwa [dist_comm]
  choose q hq using point
  refine ⟨q, ?_, hq⟩
  intro i j heq
  by_contra hij
  apply Set.disjoint_left.mp (w.disjoint_closures hij) (subset_closure (hq i))
  rw [heq]
  exact subset_closure (hq j)

/-- In the actual Hausdorff metric, each sufficiently close PL sphere has a
marked section. Compactness supplies finite Hausdorff edistance. -/
theorem TwoCoordinateWindows.exists_marked_section_of_hausdorffDist
    (w : TwoCoordinateWindows H p ε r) (hB : IsCompact B) {T : Set E}
    (hT : IsPLSphere 2 T) (hnear : hausdorffDist B T < r) :
    ∃ q : Fin k → T, Function.Injective q ∧ ∀ i, (q i : E) ∈ ball (p i : E) r := by
  apply w.exists_marked_section
  intro b hb
  exact exists_dist_lt_of_hausdorffDist_lt hb hnear
    (hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨b, hb⟩ hT.nonempty
      hB.isBounded hT.isPolyhedron.isCompact.isBounded)

/-- The same section lifts to distinct marks on the unit-sphere domain of an
existing Bing stage's ambient map. -/
theorem TwoCoordinateWindows.exists_stage_sphere_marks (w : TwoCoordinateWindows H p ε r)
    {e : C(S2,E)} (hB : B ⊆ range e) {a : E} {ε' δ η : ℝ} {hδε : δ ≤ ε'}
    {F : C(S2,E)} {T : Set E} {G : E ≃ₜ E}
    (stage : BingPLSphereAmbientApproximants.AmbientSphereStage e B a ε' δ η hδε F T G)
    (hη : η ≤ r) :
    ∃ z : Fin k → S2, Function.Injective z ∧ ∀ i, G (z i : E) ∈ T ∩ ball (p i : E) r := by
  classical
  obtain ⟨q, hq, hw⟩ := w.exists_marked_section (T := T) (by
    intro b hb
    obtain ⟨u, rfl⟩ := hB hb
    obtain ⟨x, hx, hd⟩ := stage.boundary_near_sphere u
    exact ⟨x, hx, hd.trans_le hη⟩)
  have liftPoint (i : Fin k) : ∃ z : S2, G (z : E) = (q i : E) := by
    have hm : (q i : E) ∈ G '' sphere (0 : E) 1 := stage.sphere_image.ge (q i).property
    obtain ⟨x, hx, h⟩ := hm
    exact ⟨⟨x, hx⟩, h⟩
  choose z hz using liftPoint
  refine ⟨z, ?_, ?_⟩
  · intro i j h
    apply hq
    apply Subtype.ext
    calc
      (q i : E) = G (z i : E) := (hz i).symm
      _ = G (z j : E) := by rw [h]
      _ = (q j : E) := hz j
  · intro i
    rw [hz i]
    exact ⟨(q i).property, hw i⟩

end Sections

/-- Choose the marks from compactness. Their mesh is measured in both
coordinates and is independent of the later disjoint-window radius. -/
theorem exists_finite_net_two_coordinate_windows (B : Set E) (hB : IsCompact B) (H : E ≃ₜ E)
    {mesh ε : ℝ} (hmesh : 0 < mesh) (hε : 0 < ε) :
    ∃ (k : ℕ) (p : Fin k → B) (r : ℝ), Function.Injective p ∧
      (∀ x ∈ B, ∃ i, dist x (p i : E) < mesh ∧ dist (H.symm x) (H.symm (p i : E)) < mesh) ∧
      TwoCoordinateWindows H p ε r := by
  classical
  let U (y : B) := ball (y : E) mesh ∩ H.symm ⁻¹' ball (H.symm (y : E)) mesh
  have ho (y : B) : IsOpen (U y) :=
    (isOpen_ball : IsOpen (ball (y : E) mesh)).inter
      ((isOpen_ball : IsOpen (ball (H.symm (y : E)) mesh)).preimage H.symm.continuous)
  have hcov : B ⊆ ⋃ y : B, U y := by
    intro x hx
    refine mem_iUnion.mpr ⟨(⟨x, hx⟩ : B), ?_⟩
    change dist x x < mesh ∧ dist (H.symm x) (H.symm x) < mesh
    simpa only [dist_self] using And.intro hmesh hmesh
  obtain ⟨s, hs⟩ := hB.elim_finite_subcover U ho hcov
  let t := (Fintype.equivFin ↥s).symm
  let p (i : Fin (Fintype.card ↥s)) : B := (t i).val
  have hp : Function.Injective p := Subtype.val_injective.comp t.injective
  obtain ⟨r, hw⟩ := exists_two_coordinate_windows H p hp hε
  refine ⟨_, p, r, hp, ?_, hw⟩
  intro x hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
  change dist x (y : E) < mesh ∧ dist (H.symm x) (H.symm (y : E)) < mesh at hxy
  let i := t.symm ⟨y, hys⟩
  have hi : p i = y := congrArg Subtype.val (t.apply_symm_apply ⟨y, hys⟩)
  exact ⟨i, by rw [hi]; exact hxy⟩

/-- Two-coordinate finite nets and disjoint windows for the actual projected
fixed-word boundary, for any current ambient homeomorphism. -/
theorem exists_fixed_word_finite_net_two_coordinate_windows (H : E ≃ₜ E) {mesh ε : ℝ}
    (hmesh : 0 < mesh) (hε : 0 < ε) :
    ∃ (k : ℕ) (p : Fin k → BingActualFixedWordThreeColor.fixedWordBoundary) (r : ℝ),
      Function.Injective p ∧ (∀ x ∈ BingActualFixedWordThreeColor.fixedWordBoundary, ∃ i,
        dist x (p i : E) < mesh ∧ dist (H.symm x) (H.symm (p i : E)) < mesh) ∧
      TwoCoordinateWindows H p ε r := by
  exact exists_finite_net_two_coordinate_windows _ (by
    rw [BingActualFixedWordThreeColor.fixedWordBoundary_eq_embedding_range]
    exact isCompact_range R148ActualEuclideanBoundarySphere.boundaryEmbedding.continuous) H hmesh hε

end RauzyN4.BingAdaptiveTwoCoordinateWindows
