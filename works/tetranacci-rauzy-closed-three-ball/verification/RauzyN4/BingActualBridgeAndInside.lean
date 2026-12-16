/- Two geometric constructions: actual detour PL bridges and original inside PL-ball engulfing/exhaustion.
The source units are combined to load the fixed certified dependency environment once per independent build. -/
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import RauzyN4.BingCapFiberDetour
import RauzyN4.BingEuclideanSphereChart
import RauzyN4.PinnedLoopCompatible
import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation
import DifferentialGeometry.Topology.SimplicialComplex.EdgeConnectivity
import DifferentialGeometry.Topology.PiecewiseLinear.OpenPLPath
import RauzyN4.BingSidePLSphereApproximation
import RauzyN4.OriginalComplementOneULCCertified
import RauzyN4.R148ActualEuclideanBoundarySphere
import RauzyN4.OriginalBallUnion
import DifferentialGeometry.Topology.CompactSetConnectedNeighborhood

/- Original source unit: BingClosedCapCrossingPath. Public names and source proofs preserved. -/
section OriginBingClosedCapCrossingPath
noncomputable section

open Set Topology

namespace RauzyN4.BingClosedCapCrossingPath

set_option autoImplicit false
set_option Elab.async false

/-- Last contact with `A` before the first contact with `B` gives a genuine
crossing path whose entire open parameter interval avoids both closed sets.
The new path is a restriction and affine reparametrization of the supplied
path, so every geometric range bound is inherited. -/
theorem exists_crossing_path {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {x y : X} (g : Path x y) (hx : x ∈ A) (hy : y ∈ B)
    (havoid : ∀ t : unitInterval, g t ∉ A ∩ B) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ p : Path u v,
      u ≠ v ∧ range p ⊆ range g ∧
      (∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → p t ∉ A ∪ B) := by
  let T : Set unitInterval := g ⁻¹' B
  have hT : IsCompact T := (hB.preimage g.continuous).isCompact
  have hTne : T.Nonempty := ⟨1, by simpa [T] using hy⟩
  obtain ⟨b, hb⟩ := hT.exists_isLeast hTne
  let S : Set unitInterval := Iic b ∩ g ⁻¹' A
  have hS : IsCompact S :=
    (isClosed_Iic.inter (hA.preimage g.continuous)).isCompact
  have hSne : S.Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · exact (show (0 : unitInterval) ≤ b from bot_le)
    · simpa using hx
  obtain ⟨a, ha⟩ := hS.exists_isGreatest hSne
  have hab : a < b := by
    rcases (show a ≤ b from ha.1.1).lt_or_eq with h | h
    · exact h
    · exfalso
      exact havoid b ⟨h ▸ ha.1.2, hb.1⟩
  have habR : (a : ℝ) < (b : ℝ) := hab
  let r : unitInterval → unitInterval := fun t =>
    ⟨(a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ), by
      have hnonneg := mul_nonneg (sub_nonneg.mpr habR.le) t.property.1
      have hupper := mul_le_of_le_one_right (sub_nonneg.mpr habR.le) t.property.2
      constructor
      · linarith [a.property.1]
      · linarith [b.property.2]⟩
  have hr0 : r 0 = a := by
    apply Subtype.ext
    simp [r]
  have hr1 : r 1 = b := by
    apply Subtype.ext
    change (a : ℝ) + ((b : ℝ) - (a : ℝ)) * 1 = (b : ℝ)
    ring
  have hrcont : Continuous r := by
    dsimp [r]
    fun_prop
  let p : Path (g a) (g b) :=
    { toFun := fun t => g (r t)
      continuous_toFun := g.continuous.comp hrcont
      source' := congrArg g hr0
      target' := congrArg g hr1 }
  refine ⟨g a, ha.1.2, g b, hb.1, p, ?_, ?_, ?_⟩
  · intro heq
    exact havoid b ⟨heq ▸ ha.1.2, hb.1⟩
  · rintro z ⟨t, rfl⟩
    exact ⟨r t, rfl⟩
  · intro t ht0 ht1
    have hart : a < r t := by
      change (a : ℝ) < (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ)
      have := mul_pos (sub_pos.mpr habR) ht0
      linarith
    have hrtb : r t < b := by
      change (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ) < (b : ℝ)
      have := mul_lt_mul_of_pos_left ht1 (sub_pos.mpr habR)
      linarith
    intro hbad
    rcases hbad with hbad | hbad
    · have hle := ha.2 (show r t ∈ S from ⟨hrtb.le, hbad⟩)
      exact (not_le_of_gt hart) hle
    · have hle := hb.2 (show r t ∈ T from hbad)
      exact (not_le_of_gt hrtb) hle

end RauzyN4.BingClosedCapCrossingPath

end
end OriginBingClosedCapCrossingPath

/- Original source unit: BingCapDetourCrossingBridge. Public names and source proofs preserved. -/
section OriginBingCapDetourCrossingBridge
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingCapDetourCrossingBridge

open BingOriginalGlobalSeam BingOriginalSphereRetraction BingWholeSeamSides
open BingOriginalTargetSeam BingCapFiberDetour R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {a : E} {ε κ : ℝ} {w : GlobalSeam a ε κ} {θ : ℝ}
variable {W : SignedCollar w.D heightCoordinate w.T.t w.J θ}

/-- An actual short ambient bridge between the two complementary caps of
the chosen actual seam. Its open parameter interval is disjoint from the
entire approximating sphere. The whole bridge stays in the original
inside component and avoids the seam, including at its endpoints.

No embeddedness or filling disk is asserted: those are further geometric
operations, not consequences of the range and separation fields below. -/
structure CrossingBridge (w : GlobalSeam a ε κ)
    (W : SignedCollar w.D heightCoordinate w.T.t w.J θ) (p : E) (r : ℝ) where
  u : w.s.P.space
  v : w.s.P.space
  opposite : Opposite W u v
  distinct : u ≠ v
  path : Path u.val v.val
  inside : ∀ t : unitInterval, path t ∈ euclideanInside
  small : ∀ t : unitInterval, dist (path t) p < r
  avoids : ∀ t : unitInterval, path t ∉ w.J
  interior_off : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
    path t ∉ w.s.P.space

/-- The closed-cap first/last-contact construction applied to a real
ambient path. Every conclusion concerns the same actual `P` and `J`. -/
theorem bridge_of_small_path {p : E} {r : ℝ} {x y : w.s.P.space}
    (hop : Opposite W x y) (g : Path x.val y.val)
    (hinside : ∀ t : unitInterval, g t ∈ euclideanInside)
    (hsmall : ∀ t : unitInterval, dist (g t) p < r)
    (havoid : ∀ t : unitInterval, g t ∉ w.J) :
    Nonempty (CrossingBridge w W p r) := by
  have Lo : IsPLBall 2 W.disks.lower := ⟨_, W.disks.lower_disk⟩
  have Hi : IsPLBall 2 W.disks.upper := ⟨_, W.disks.upper_disk⟩
  have hLo : W.disks.lower ⊆ w.s.P.space :=
    subset_union_left.trans W.disks.covers.subset
  have hHi : W.disks.upper ⊆ w.s.P.space :=
    subset_union_right.trans W.disks.covers.subset
  have control : ∀ z ∈ range g,
      z ∈ euclideanInside ∧ dist z p < r ∧ z ∉ w.J := by
    rintro z ⟨t, rfl⟩
    exact ⟨hinside t, hsmall t, havoid t⟩
  rcases hop with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨u, hu, v, hv, f, hne, hsub, hoff⟩ :=
      BingClosedCapCrossingPath.exists_crossing_path Lo.isPolyhedron.isClosed
        Hi.isPolyhedron.isClosed g hx hy
        (fun t ht => havoid t (W.disks.meets.subset ht))
    refine ⟨{
      u := ⟨u, hLo hu⟩
      v := ⟨v, hHi hv⟩
      opposite := Or.inl ⟨hu, hv⟩
      distinct := fun h => hne (congrArg Subtype.val h)
      path := f
      inside := fun t => (control _ (hsub ⟨t, rfl⟩)).1
      small := fun t => (control _ (hsub ⟨t, rfl⟩)).2.1
      avoids := fun t => (control _ (hsub ⟨t, rfl⟩)).2.2
      interior_off := ?_ }⟩
    intro t ht0 ht1 hP
    exact hoff t ht0 ht1 (W.disks.covers.symm.subset hP)
  · obtain ⟨u, hu, v, hv, f, hne, hsub, hoff⟩ :=
      BingClosedCapCrossingPath.exists_crossing_path Hi.isPolyhedron.isClosed
        Lo.isPolyhedron.isClosed g hx hy
        (fun t ht => havoid t (W.disks.meets.subset ⟨ht.2, ht.1⟩))
    refine ⟨{
      u := ⟨u, hHi hu⟩
      v := ⟨v, hLo hv⟩
      opposite := Or.inr ⟨hu, hv⟩
      distinct := fun h => hne (congrArg Subtype.val h)
      path := f
      inside := fun t => (control _ (hsub ⟨t, rfl⟩)).1
      small := fun t => (control _ (hsub ⟨t, rfl⟩)).2.1
      avoids := fun t => (control _ (hsub ⟨t, rfl⟩)).2.2
      interior_off := ?_ }⟩
    intro t ht0 ht1 hP
    apply hoff t ht0 ht1
    exact (W.disks.covers.symm.subset hP).symm

/-- A uniform threshold, chosen before the actual stage and collar,
turns every actual detour witness into a short bridge with interior
completely off the approximating sphere. Original-complement local
path connectivity supplies the path; the closed-cap construction
supplies its two real contact points and the open-interval avoidance.

This is a producer: no local path, small carrier, disk, relative
nullhomotopy, or replacement certificate is an input. -/
theorem uniform_crossing_bridge_of_fiber_detour {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) :
    ∃ η > 0, ∀ {a : E} {ε κ θ : ℝ} (w : GlobalSeam a ε κ)
      (W : SignedCollar w.D heightCoordinate w.T.t w.J θ),
      ε < η → ∀ D : FiberDetour w W d,
      Nonempty (CrossingBridge w W (e (w.D.q D.x)) r) := by
  let R : ℝ := min r (d / 4)
  have hR : 0 < R := lt_min hr (by linarith)
  have hRr : R ≤ r := min_le_left _ _
  have hRd : R ≤ d / 4 := min_le_right _ _
  obtain ⟨η, hη, hηR, join⟩ :=
    BingEuclideanSphereChart.exists_uniform_small_component_paths_near_compact
      e boundaryEmbedding_isClosedEmbedding.isEmbedding (range e)
      (isCompact_range e.continuous) hR
  refine ⟨η, hη, ?_⟩
  intro a ε κ θ w W hε D
  let p : E := e (w.D.q D.x)
  have hscale : 2 * w.δ < η := w.error_lt.trans hε
  have hcomp : connectedComponentIn (range e)ᶜ a = euclideanInside := by
    rw [show range e = euclideanBoundary from boundaryEmbedding_range]
    exact connectedComponentIn_eq_inside w.s.anchor_inside
  have hx : D.x.val ∈ ball p η ∩ connectedComponentIn (range e)ᶜ a := by
    refine ⟨mem_ball.mpr ?_, ?_⟩
    · have hn : dist D.x.val p < 2 * w.δ := by
        simpa only [p, dist_comm] using w.q_near D.x
      exact hn.trans hscale
    · rw [hcomp]
      exact w.s.inside D.x.property
  have hy : D.y.val ∈ ball p η ∩ connectedComponentIn (range e)ᶜ a := by
    refine ⟨mem_ball.mpr ?_, ?_⟩
    · have hn : dist D.y.val p < 2 * w.δ := by
        dsimp [p]
        rw [D.same]
        simpa only [dist_comm] using w.q_near D.y
      exact hn.trans hscale
    · rw [hcomp]
      exact w.s.inside D.y.property
  obtain ⟨g, hg⟩ := join p ⟨w.D.q D.x, rfl⟩ a D.x.val D.y.val hx hy
  have ball_avoids : ∀ z ∈ ball p R, z ∉ w.J := by
    intro z hz hzJ
    have hzP : z ∈ w.s.P.space :=
      W.disks.covers.subset (Or.inl (W.disks.meets.symm.subset hzJ).1)
    let q : w.s.P.space := ⟨z, hzP⟩
    have hlevel : w.D.q q ∈ level w.A w.T.t :=
      w.essential.range_eq.subset ⟨⟨z, hzJ⟩, rfl⟩
    have hfar := D.away _ hlevel
    have hnear : dist z (e (w.D.q q)) < 2 * w.δ := by
      simpa only [q, dist_comm] using w.q_near q
    have hzp : dist p z < R := by
      simpa only [dist_comm] using (mem_ball.mp hz)
    have htriangle := dist_triangle p z (e (w.D.q q))
    change d ≤ dist p (e (w.D.q q)) at hfar
    linarith
  apply bridge_of_small_path D.opposite g
  · intro t
    rw [← hcomp]
    exact (hg t).2
  · intro t
    exact (mem_ball.mp (hg t).1).trans_le hRr
  · intro t
    exact ball_avoids _ (hg t).1

end RauzyN4.BingCapDetourCrossingBridge

end
end OriginBingCapDetourCrossingBridge

/- Original source unit: BingPolyhedralArcCompatible. Public names and source proofs preserved. -/
section OriginBingPolyhedralArcCompatible
noncomputable section

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors

The two arc-extraction proofs from Section34PolyhedralArc are retained
against the already certified WalkArcPath declarations in
PinnedLoopCompatible. Importing the raw WalkArcPath module alongside
that certified bundle would duplicate the same declarations.
-/

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
private theorem isPLPath_edgePath {K : Geometry.SimplicialComplex ℝ E}
    {u v : K.vertices} (h : (SimplicialComplex.edgeGraph K).Adj u v) : IsPLPath (edgePath h) := by
  refine (isPiecewiseAffineOn_of_affine_of_isHPolytope
    (AffineMap.lineMap (u : E) (v : E)) isHPolytope_Icc).congr fun t ht => ?_
  rw [Path.extend_apply _ ht, edgePath_apply, AffineMap.lineMap_apply_module]

open Classical in
private theorem isPLPath_arcPath {K : Geometry.SimplicialComplex ℝ E} :
    ∀ {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v), IsPLPath (arcPath p)
  | _, _, .nil => isPLPath_of_forall_eq _ (fun t ht => by
      rw [arcPath_nil, Path.extend_apply _ ht]; rfl)
  | _, _, .cons h .nil => by rw [arcPath_cons_nil]; exact isPLPath_edgePath h
  | _, _, .cons h (.cons h' p) => by
      rw [arcPath_cons_cons]
      exact (isPLPath_edgePath h).trans (isPLPath_arcPath (.cons h' p))

open Classical in
theorem exists_isPLHomeomorphOn_Icc_arcCarrier_of_isPath
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v)
    (hp : p.IsPath) (hpos : 0 < p.length) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (arcCarrier p) ∧
      γ 0 = u ∧ γ 1 = v := by
  let γ : ℝ → E := fun t => (arcPath p).extend t
  have himage : γ '' Icc (0 : ℝ) 1 = arcCarrier p := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by dsimp [γ]; rw [Path.extend_apply _ ht]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, by dsimp [γ]; rw [Path.extend_apply _ t.2]⟩
  have hinj : InjOn γ (Icc 0 1) := by
    intro s hs t ht hst
    have heq := arcPath_injective p hp hpos (Subtype.ext
      (show (arcPath p ⟨s, hs⟩ : E) = (arcPath p ⟨t, ht⟩ : E) by
        simpa only [γ, Path.extend_apply _ hs, Path.extend_apply _ ht] using hst))
    exact congrArg Subtype.val heq
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [← himage]
    exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      isHPolytope_Icc.isPolyhedron (isPLPath_arcPath p) hinj.bijOn_image
  · change ((arcPath p).extend 0 : E) = u
    rw [Path.extend_zero]
    rfl
  · change ((arcPath p).extend 1 : E) = v
    rw [Path.extend_one]
    rfl

open Classical in
theorem IsPolyhedron.exists_isPLHomeomorphOn_Icc_subset_of_isPreconnected
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolyhedron P) (hconn : IsPreconnected P)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1) ∧
      γ 0 = x ∧ γ 1 = y ∧ γ '' Icc 0 1 ⊆ P := by
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let q : Fin 2 → E := ![x, y]
  obtain ⟨L, hLK, hLfin, hLq⟩ := exists_isSubdivision_subcomplexes K
    (fun i : Fin 2 => ({q i} : Set E)) (fun _ => (isHPolytope_singleton _).isPolyhedron)
    (fun i => singleton_subset_iff.mpr (hKspace.symm ▸ by fin_cases i <;> assumption))
  let _ : Finite L.faces := hLfin.to_subtype
  have hLspace : L.space = P := hLK.space_eq.trans hKspace
  have hv (i : Fin 2) : q i ∈ L.vertices := by
    obtain ⟨s, ⟨hs, hsub⟩, -⟩ := mem_iUnion₂.mp ((hLq i).subset (mem_singleton (q i)))
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
    have heq : v = q i := hsub (subset_convexHull ℝ _ hv)
    rw [← heq]
    exact L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  let a : L.vertices := ⟨x, hv 0⟩
  let b : L.vertices := ⟨y, hv 1⟩
  obtain ⟨p, hp⟩ := (edgeGraph_preconnected_of_isPreconnected_space L
    (hLspace.symm ▸ hconn)).exists_isPath a b
  have hpos : 0 < p.length := by
    by_contra h
    have heq := p.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h)
    exact hne (congrArg Subtype.val heq)
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isPLHomeomorphOn_Icc_arcCarrier_of_isPath p hp hpos
  refine ⟨γ, ?_, hγ0, hγ1, ?_⟩
  · rw [hγ.image_eq]
    exact hγ
  · rw [hγ.image_eq, ← hLspace]
    exact pathCarrier_subset_space (arcPath p)

end DifferentialGeometry.Topology.PiecewiseLinear

end
end OriginBingPolyhedralArcCompatible

/- Original source unit: BingCapDetourPLBridge. Public names and source proofs preserved. -/
section OriginBingCapDetourPLBridge
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingCapDetourPLBridge

open BingOriginalGlobalSeam BingOriginalSphereRetraction BingWholeSeamSides
open BingOriginalTargetSeam BingCapFiberDetour BingCapDetourCrossingBridge
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- A piecewise affine path between two closed sets, avoiding their
intersection, contains an actual embedded PL crossing arc. The image
of the arc stays inside the original path image, and its entire open
parameter interval avoids both closed sets. -/
theorem exists_PL_crossing_arc {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    {x y : E} (f : ℝ → E) (hf : IsPiecewiseAffineOn f (Icc 0 1))
    (h0 : f 0 = x) (h1 : f 1 = y) (hx : x ∈ A) (hy : y ∈ B)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, f t ∉ A ∩ B) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ γ : ℝ → E,
      IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1) ∧
      γ 0 = u ∧ γ 1 = v ∧ u ≠ v ∧
      γ '' Icc 0 1 ⊆ f '' Icc 0 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ A ∪ B) := by
  let g : Path x y := Path.ofLine hf.continuousOn h0 h1
  let T : Set unitInterval := g ⁻¹' B
  have hT : IsCompact T := (hB.preimage g.continuous).isCompact
  have hTne : T.Nonempty := ⟨1, by simpa [T] using hy⟩
  obtain ⟨b, hb⟩ := hT.exists_isLeast hTne
  let S : Set unitInterval := Iic b ∩ g ⁻¹' A
  have hS : IsCompact S :=
    (isClosed_Iic.inter (hA.preimage g.continuous)).isCompact
  have hSne : S.Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · exact (show (0 : unitInterval) ≤ b from bot_le)
    · simpa using hx
  obtain ⟨a, ha⟩ := hS.exists_isGreatest hSne
  have haA : f (a : ℝ) ∈ A := ha.1.2
  have hbB : f (b : ℝ) ∈ B := hb.1
  have hab : a < b := by
    rcases (show a ≤ b from ha.1.1).lt_or_eq with h | h
    · exact h
    · exfalso
      exact havoid (b : ℝ) b.property ⟨h ▸ haA, hbB⟩
  have habR : (a : ℝ) < (b : ℝ) := hab
  have hsub : Icc (a : ℝ) (b : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨a.property.1.trans ht.1, ht.2.trans b.property.2⟩
  have hinter : ∀ t ∈ Ioo (a : ℝ) (b : ℝ), f t ∉ A ∪ B := by
    intro t ht hbad
    let z : unitInterval := ⟨t, hsub ⟨ht.1.le, ht.2.le⟩⟩
    rcases hbad with hbad | hbad
    · have hza := ha.2 (show z ∈ S from ⟨ht.2.le, hbad⟩)
      have hzaR : t ≤ (a : ℝ) := hza
      exact (not_le_of_gt ht.1) hzaR
    · have hbz := hb.2 (show z ∈ T from hbad)
      have hbzR : (b : ℝ) ≤ t := hbz
      exact (not_le_of_gt ht.2) hbzR
  have hrestrict : IsPiecewiseAffineOn f (Icc (a : ℝ) (b : ℝ)) :=
    hf.mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron hsub
  have hG : IsPolyhedron (f '' Icc (a : ℝ) (b : ℝ)) :=
    hrestrict.isPolyhedron_image isHPolytope_Icc.isPolyhedron
  have hGconn : IsPreconnected (f '' Icc (a : ℝ) (b : ℝ)) :=
    isPreconnected_Icc.image f hrestrict.continuousOn
  have hne : f (a : ℝ) ≠ f (b : ℝ) := by
    intro heq
    exact havoid (b : ℝ) b.property ⟨heq ▸ haA, hbB⟩
  obtain ⟨γ, hγ, hγ0, hγ1, hγsub⟩ :=
    hG.exists_isPLHomeomorphOn_Icc_subset_of_isPreconnected hGconn
      ⟨(a : ℝ), ⟨le_rfl, habR.le⟩, rfl⟩
      ⟨(b : ℝ), ⟨habR.le, le_rfl⟩, rfl⟩ hne
  refine ⟨f (a : ℝ), haA, f (b : ℝ), hbB, γ, hγ, hγ0, hγ1, hne,
    hγsub.trans (image_mono hsub), ?_⟩
  intro t ht hbad
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨s, hs, heq⟩ := hγsub ⟨t, htI, rfl⟩
  by_cases hsa : s = (a : ℝ)
  · have heq0 : γ t = γ 0 := heq.symm.trans ((congrArg f hsa).trans hγ0.symm)
    exact (ne_of_gt ht.1) (hγ.bijOn.injOn htI ⟨le_rfl, zero_le_one⟩ heq0)
  by_cases hsb : s = (b : ℝ)
  · have heq1 : γ t = γ 1 := heq.symm.trans ((congrArg f hsb).trans hγ1.symm)
    exact (ne_of_lt ht.2) (hγ.bijOn.injOn htI ⟨zero_le_one, le_rfl⟩ heq1)
  have hsI : s ∈ Ioo (a : ℝ) (b : ℝ) :=
    ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), lt_of_le_of_ne hs.2 hsb⟩
  exact hinter s hsI (heq.symm ▸ hbad)

variable {a : E} {ε κ : ℝ} {w : GlobalSeam a ε κ} {θ : ℝ}
variable {W : SignedCollar w.D heightCoordinate w.T.t w.J θ}

/-- A real embedded PL arc, with endpoints in opposite actual caps,
whose interior is completely off the actual approximating sphere. -/
structure PLBridge (w : GlobalSeam a ε κ)
    (W : SignedCollar w.D heightCoordinate w.T.t w.J θ) (p : E) (r : ℝ) where
  u : w.s.P.space
  v : w.s.P.space
  opposite : Opposite W u v
  distinct : u ≠ v
  arc : ℝ → E
  pl : IsPLHomeomorphOn arc (Icc 0 1) (arc '' Icc 0 1)
  source : arc 0 = u.val
  target : arc 1 = v.val
  inside : ∀ t ∈ Icc (0 : ℝ) 1, arc t ∈ euclideanInside
  small : ∀ t ∈ Icc (0 : ℝ) 1, dist (arc t) p < r
  avoids : ∀ t ∈ Icc (0 : ℝ) 1, arc t ∉ w.J
  interior_off : ∀ t ∈ Ioo (0 : ℝ) 1, arc t ∉ w.s.P.space

/-- The existing actual bridge is first replaced by a PA path in its
original open allowed region. Last/first contacts with the two closed
caps then give a compact polyhedral carrier; an embedded PL arc is
extracted from that very carrier. -/
theorem CrossingBridge.exists_PLBridge {p : E} {r : ℝ}
    (B : CrossingBridge w W p r) : Nonempty (PLBridge w W p r) := by
  let O : Set E := (euclideanInside ∩ ball p r) \ w.J
  have hJ : IsClosed w.J := (w.circles w.J w.member).isPolyhedron.isClosed
  have hO : IsOpen O := (euclideanInside_isOpen.inter isOpen_ball).sdiff hJ
  have hmap : ∀ t : unitInterval, B.path t ∈ O :=
    fun t => ⟨⟨B.inside t, mem_ball.mpr (B.small t)⟩, B.avoids t⟩
  have hkeep : range B.path ⊆ connectedComponentIn O B.u.val :=
    (isPreconnected_range B.path.continuous).subset_connectedComponentIn
      ⟨0, B.path.source⟩ (by rintro z ⟨t, rfl⟩; exact hmap t)
  have hx : B.u.val ∈ connectedComponentIn O B.u.val := hkeep ⟨0, B.path.source⟩
  have hy : B.v.val ∈ connectedComponentIn O B.u.val := hkeep ⟨1, B.path.target⟩
  obtain ⟨f, hf, hf0, hf1, hfmap⟩ :=
    exists_piecewiseAffine_path_of_isOpen hO.connectedComponentIn
      isPreconnected_connectedComponentIn hx hy
  have hfO : MapsTo f (Icc 0 1) O :=
    hfmap.mono_right (connectedComponentIn_subset O B.u.val)
  have control : ∀ z ∈ f '' Icc (0 : ℝ) 1,
      z ∈ euclideanInside ∧ dist z p < r ∧ z ∉ w.J := by
    rintro z ⟨t, ht, rfl⟩
    exact ⟨(hfO ht).1.1, mem_ball.mp (hfO ht).1.2, (hfO ht).2⟩
  have Lo : IsPLBall 2 W.disks.lower := ⟨_, W.disks.lower_disk⟩
  have Hi : IsPLBall 2 W.disks.upper := ⟨_, W.disks.upper_disk⟩
  have hLo : W.disks.lower ⊆ w.s.P.space :=
    subset_union_left.trans W.disks.covers.subset
  have hHi : W.disks.upper ⊆ w.s.P.space :=
    subset_union_right.trans W.disks.covers.subset
  rcases B.opposite with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨u, hu, v, hv, γ, hγ, hγ0, hγ1, hne, hsub, hoff⟩ :=
      exists_PL_crossing_arc Lo.isPolyhedron.isClosed Hi.isPolyhedron.isClosed
        f hf hf0 hf1 hx hy
        (fun t ht hboth => (hfO ht).2 (W.disks.meets.subset hboth))
    refine ⟨{
      u := ⟨u, hLo hu⟩
      v := ⟨v, hHi hv⟩
      opposite := Or.inl ⟨hu, hv⟩
      distinct := fun h => hne (congrArg Subtype.val h)
      arc := γ
      pl := hγ
      source := hγ0
      target := hγ1
      inside := fun t ht => (control _ (hsub ⟨t, ht, rfl⟩)).1
      small := fun t ht => (control _ (hsub ⟨t, ht, rfl⟩)).2.1
      avoids := fun t ht => (control _ (hsub ⟨t, ht, rfl⟩)).2.2
      interior_off := ?_ }⟩
    intro t ht hP
    exact hoff t ht (W.disks.covers.symm.subset hP)
  · obtain ⟨u, hu, v, hv, γ, hγ, hγ0, hγ1, hne, hsub, hoff⟩ :=
      exists_PL_crossing_arc Hi.isPolyhedron.isClosed Lo.isPolyhedron.isClosed
        f hf hf0 hf1 hx hy
        (fun t ht hboth => (hfO ht).2 (W.disks.meets.subset ⟨hboth.2, hboth.1⟩))
    refine ⟨{
      u := ⟨u, hHi hu⟩
      v := ⟨v, hLo hv⟩
      opposite := Or.inr ⟨hu, hv⟩
      distinct := fun h => hne (congrArg Subtype.val h)
      arc := γ
      pl := hγ
      source := hγ0
      target := hγ1
      inside := fun t ht => (control _ (hsub ⟨t, ht, rfl⟩)).1
      small := fun t ht => (control _ (hsub ⟨t, ht, rfl⟩)).2.1
      avoids := fun t ht => (control _ (hsub ⟨t, ht, rfl⟩)).2.2
      interior_off := ?_ }⟩
    intro t ht hP
    exact hoff t ht (W.disks.covers.symm.subset hP).symm

/-- The stage threshold precedes all actual stages, collars and detour
witnesses. The output is an embedded PL arc, with no geometric witness
or disk supplied by the caller. -/
theorem uniform_PLBridge_of_fiber_detour {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    ∃ η > 0, ∀ {a : E} {ε κ θ : ℝ} (w : GlobalSeam a ε κ)
      (W : SignedCollar w.D heightCoordinate w.T.t w.J θ),
      ε < η → ∀ D : FiberDetour w W d,
      Nonempty (PLBridge w W (e (w.D.q D.x)) r) := by
  obtain ⟨η, hη, produce⟩ := uniform_crossing_bridge_of_fiber_detour hd hr
  refine ⟨η, hη, ?_⟩
  intro a ε κ θ w W hε D
  obtain ⟨B⟩ := produce w W hε D
  exact CrossingBridge.exists_PLBridge B

end RauzyN4.BingCapDetourPLBridge

end
end OriginBingCapDetourPLBridge

/- Original source unit: BingOriginalInsideEuclidean. Public names and source proofs preserved. -/
section OriginBingOriginalInsideEuclidean
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingOriginalInsideEuclidean
open R148ActualEuclideanBoundarySphere BrownLocalEngulfing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Elementary containment: a bounded set with frontier in a bounded set
whose complement is connected cannot extend outside that set. -/
theorem bounded_closure_subset_of_frontier_subset {X D : Set E}
    (hX : Bornology.IsBounded X) (hXc : IsConnected Xᶜ)
    (hD : Bornology.IsBounded D) (hfr : frontier D ⊆ X) : closure D ⊆ X := by
  have hsub : Xᶜ ⊆ interior D ∪ (closure D)ᶜ := by
    intro z hz
    by_cases hzD : z ∈ closure D
    · left
      by_contra hzi
      exact hz (hfr ⟨hzD, hzi⟩)
    · exact Or.inr hzD
  have hdisj : Disjoint (interior D) (closure D)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  rcases hXc.isPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      hdisj hsub with h | h
  · exfalso
    have hcov : (univ : Set E) ⊆ X ∪ D := fun z _ => by
      by_cases hz : z ∈ X
      · exact Or.inl hz
      · exact Or.inr (interior_subset (h hz))
    exact NormedSpace.unbounded_univ ℝ E ((hX.union hD).subset hcov)
  · intro z hz
    by_contra hzX
    exact h hzX hz

/-- An actual separating PL sphere produces an actual bounded PL ball in the
original inside, and separation puts the whole marked compactum in its interior. -/
theorem ball_of_separating_sphere {S K : Set E}
    (hS : IsPLSphere 2 S) (hSU : S ⊆ euclideanInside)
    (hsep : Separates S (range boundaryEmbedding) K) :
    ∃ B : Set E, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ euclideanInside := by
  obtain ⟨B, hB, hfront, hBbounded, _, _, _, hBc, _⟩ :=
    hS.exists_isPLBall_complement_components
  have hBclosed : IsClosed B := hB.isPolyhedron.isCompact.isClosed
  have hUbounded : Bornology.IsBounded euclideanInside :=
    euclideanTile_isCompact.isBounded.subset (by
      rw [euclideanInside_eq_interior]
      exact interior_subset)
  have hUc : IsConnected euclideanInsideᶜ := by
    rw [← closureOutside]
    exact euclideanOutside_isConnected.closure
  have hBU : B ⊆ euclideanInside := subset_closure.trans
    (bounded_closure_subset_of_frontier_subset hUbounded hUc hBbounded
      (hfront.symm ▸ hSU))
  have hSB : S ⊆ B := hfront ▸ hBclosed.frontier_subset
  refine ⟨B, hB, ?_, hBU⟩
  intro x hxK
  by_contra hxi
  have hxS : x ∉ S := hsep.right_subset_compl hxK
  have hxB : x ∉ B := by
    intro hx
    exact hxS (hfront ▸ (mem_frontier_iff_notMem_interior hx).mpr hxi)
  letI : SimplyConnectedSpace StandardSphere := sphereTwoSimplyConnectedSpace
  obtain ⟨y, hy⟩ := range_nonempty boundaryEmbedding
  have hyB : y ∉ B := by
    intro hyB
    exact actualComplementPair.left_subset_compl (hBU hyB)
      (boundaryEmbedding_range.subset hy)
  have hsub : Bᶜ ⊆ connectedComponentIn Sᶜ x :=
    hBc.isPreconnected.subset_connectedComponentIn hxB (compl_subset_compl.mpr hSB)
  exact hsep.symm.not_mem_connectedComponentIn hxK hy (hsub hyB)

/-- This producer consumes the original 1-ULC theorem, with no Bing/tameness
or closed-ball hypothesis. -/
theorem engulf_connected_compact (K : Set E) (hK : IsCompact K)
    (hKc : IsConnected K) (hKU : K ⊆ euclideanInside) :
    ∃ B : Set E, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ euclideanInside := by
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  have ha' : a ∈ (range boundaryEmbedding)ᶜ :=
    boundaryEmbedding_range.symm ▸ actualComplementPair.left_subset_compl ha
  have hcomponent : connectedComponentIn (range boundaryEmbedding)ᶜ a = euclideanInside := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha]
  have hKC : K ⊆ connectedComponentIn (range boundaryEmbedding)ᶜ a :=
    hcomponent.symm ▸ hKU
  obtain ⟨P, _, _, _, _, _, hPU, hsep, hPL⟩ :=
    BingSidePLSphereApproximation.exists_side_separating_PL_sphere_from_compact_set
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
      hK hKc hKC isOpen_univ (subset_univ _)
  exact ball_of_separating_sphere hPL
    (fun x hx => hcomponent ▸ (hPU hx).1) hsep

/-- Every compact subset of the actual original open inside is engulfed by
the interior of an actual PL ball whose entire closed carrier stays inside. -/
theorem engulf_compact (K : Set E) (hK : IsCompact K)
    (hKU : K ⊆ euclideanInside) :
    ∃ B : Set E, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ euclideanInside := by
  letI : LocallyCompactSpace euclideanInside := euclideanInside_isOpen.locallyCompactSpace
  letI : LocallyPathConnectedSpace euclideanInside :=
    euclideanInside_isOpen.locallyPathConnectedSpace
  letI : ConnectedSpace euclideanInside := isConnected_iff_connectedSpace.mp euclideanInside_isConnected
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  let K' : Set euclideanInside := (Subtype.val : euclideanInside → E) ⁻¹' K
  have hK' : IsCompact K' := Topology.IsInducing.subtypeVal.isCompact_preimage'
    hK (by rw [Subtype.range_val]; exact hKU)
  obtain ⟨V, _, hVc, _, hKV, hVcompact⟩ :=
    DifferentialGeometry.exists_isOpen_isConnected_isCompact_closure_superset
      (⟨a, ha⟩ : euclideanInside) hK'
  let L : Set E := Subtype.val '' closure V
  have hL : IsCompact L := hVcompact.image continuous_subtype_val
  have hLc : IsConnected L := hVc.closure.image _ continuous_subtype_val.continuousOn
  have hLU : L ⊆ euclideanInside := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hKL : K ⊆ L := by
    intro x hx
    exact ⟨⟨x, hKU hx⟩, subset_closure (hKV hx), rfl⟩
  obtain ⟨B, hB, hLB, hBU⟩ := engulf_connected_compact L hL hLc hLU
  exact ⟨B, hB, hKL.trans hLB, hBU⟩

def region (B : Set E) : Set euclideanInside :=
  (Subtype.val : euclideanInside → E) ⁻¹' interior B

theorem region_open (B : Set E) : IsOpen (region B) :=
  isOpen_interior.preimage continuous_subtype_val

theorem region_chart (B : Set E) (hB : IsPLBall 3 B) (hBU : B ⊆ euclideanInside) :
    Nonempty (region B ≃ₜ E) := by
  obtain ⟨e⟩ := OriginalPLBallCell.exists_interior_chart B hB
  let a : region B ≃ₜ interior B :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_val]
      exact interior_subset.trans hBU)
  exact ⟨a.trans e⟩

theorem compact_cofinal_cells (K : Set euclideanInside) (hK : IsCompact K) :
    ∃ c : Cell (X := euclideanInside) (E := E), K ⊆ c.region := by
  obtain ⟨B, hB, hKB, hBU⟩ := engulf_compact (Subtype.val '' K)
    (hK.image continuous_subtype_val) (by rintro x ⟨y, _, rfl⟩; exact y.property)
  obtain ⟨e⟩ := region_chart B hB hBU
  refine ⟨OriginalBallUnion.cellOfHomeomorph (region B) (region_open B) e, ?_⟩
  rw [OriginalBallUnion.cellOfHomeomorph_region]
  intro x hx
  exact hKB ⟨x, hx, rfl⟩

/-- The original n4 open inside, with its existing subspace topology, is R³.
No conclusion about a boundary extension of this homeomorphism is asserted. -/
theorem original_inside_homeomorph_euclidean : Nonempty (euclideanInside ≃ₜ E) := by
  obtain ⟨B, hB, _, hBU⟩ := engulf_compact ∅ isCompact_empty (empty_subset _)
  obtain ⟨e⟩ := region_chart B hB hBU
  let small : Cell (X := euclideanInside) (E := E) :=
    OriginalBallUnion.cellOfHomeomorph (region B) (region_open B) e
  let C : Set euclideanInside := (Subtype.val : euclideanInside → E) ⁻¹' B
  have hC : IsCompact C := Topology.IsInducing.subtypeVal.isCompact_preimage'
    hB.isPolyhedron.isCompact (by rw [Subtype.range_val]; exact hBU)
  have hSC : small.region ⊆ C := by
    change (OriginalBallUnion.cellOfHomeomorph (region B) (region_open B) e).region ⊆ C
    rw [OriginalBallUnion.cellOfHomeomorph_region]
    exact preimage_mono interior_subset
  letI : LocallyCompactSpace euclideanInside := euclideanInside_isOpen.locallyCompactSpace
  letI : LocallyCompactSpace small.region := small.coord.open_source.locallyCompactSpace
  exact BrownCofinalCells.exists_homeomorph small C hC hSC compact_cofinal_cells
    (CompactExhaustion.choice euclideanInside) (CompactExhaustion.choice small.region)

end RauzyN4.BingOriginalInsideEuclidean

end
end OriginBingOriginalInsideEuclidean

/- Original source unit: BingOriginalInsideExhaustion. Public names and source proofs preserved. -/
section OriginBingOriginalInsideExhaustion
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingOriginalInsideExhaustion
open R148ActualEuclideanBoundarySphere BingOriginalInsideEuclidean

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Retain the frontier identity produced by PL Schoenflies, so the given
neighborhood of the original boundary is inherited by the actual ball. -/
theorem ball_of_separating_sphere_in_neighborhood {S K W : Set E}
    (hS : IsPLSphere 2 S) (hSU : S ⊆ euclideanInside) (hSW : S ⊆ W)
    (hsep : Separates S (range boundaryEmbedding) K) :
    ∃ B : Set E, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ euclideanInside ∧
      frontier B ⊆ W := by
  obtain ⟨B, hB, hfront, hBbounded, _, _, _, hBc, _⟩ :=
    hS.exists_isPLBall_complement_components
  have hBclosed : IsClosed B := hB.isPolyhedron.isCompact.isClosed
  have hUbounded : Bornology.IsBounded euclideanInside :=
    euclideanTile_isCompact.isBounded.subset (by
      rw [euclideanInside_eq_interior]
      exact interior_subset)
  have hUc : IsConnected euclideanInsideᶜ := by
    rw [← closureOutside]
    exact euclideanOutside_isConnected.closure
  have hBU : B ⊆ euclideanInside := subset_closure.trans
    (bounded_closure_subset_of_frontier_subset hUbounded hUc hBbounded
      (hfront.symm ▸ hSU))
  have hSB : S ⊆ B := hfront ▸ hBclosed.frontier_subset
  refine ⟨B, hB, ?_, hBU, hfront.symm ▸ hSW⟩
  intro x hxK
  by_contra hxi
  have hxS : x ∉ S := hsep.right_subset_compl hxK
  have hxB : x ∉ B := by
    intro hx
    exact hxS (hfront ▸ (mem_frontier_iff_notMem_interior hx).mpr hxi)
  letI : SimplyConnectedSpace StandardSphere := sphereTwoSimplyConnectedSpace
  obtain ⟨y, hy⟩ := range_nonempty boundaryEmbedding
  have hyB : y ∉ B := by
    intro hyB
    exact actualComplementPair.left_subset_compl (hBU hyB)
      (boundaryEmbedding_range.subset hy)
  have hsub : Bᶜ ⊆ connectedComponentIn Sᶜ x :=
    hBc.isPreconnected.subset_connectedComponentIn hxB (compl_subset_compl.mpr hSB)
  exact hsep.symm.not_mem_connectedComponentIn hxK hy (hsub hyB)

theorem engulf_connected_compact_in_neighborhood (K : Set E) (hK : IsCompact K)
    (hKc : IsConnected K) (hKU : K ⊆ euclideanInside)
    (W : Set E) (hWo : IsOpen W) (hEW : range boundaryEmbedding ⊆ W) :
    ∃ B : Set E, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ euclideanInside ∧
      frontier B ⊆ W := by
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  have ha' : a ∈ (range boundaryEmbedding)ᶜ :=
    boundaryEmbedding_range.symm ▸ actualComplementPair.left_subset_compl ha
  have hcomponent : connectedComponentIn (range boundaryEmbedding)ᶜ a = euclideanInside := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha]
  have hKC : K ⊆ connectedComponentIn (range boundaryEmbedding)ᶜ a :=
    hcomponent.symm ▸ hKU
  obtain ⟨P, _, _, _, _, _, hPW, hsep, hPL⟩ :=
    BingSidePLSphereApproximation.exists_side_separating_PL_sphere_from_compact_set
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
      hK hKc hKC hWo hEW
  exact ball_of_separating_sphere_in_neighborhood hPL
    (fun x hx => hcomponent ▸ (hPW hx).1) (fun x hx => (hPW hx).2) hsep

/-- Arbitrary compacta are engulfed while the whole new ball frontier is
forced into any prescribed open neighborhood of the original boundary. -/
theorem engulf_compact_in_neighborhood (K : Set E) (hK : IsCompact K)
    (hKU : K ⊆ euclideanInside)
    (W : Set E) (hWo : IsOpen W) (hEW : range boundaryEmbedding ⊆ W) :
    ∃ B : Set E, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ euclideanInside ∧
      frontier B ⊆ W := by
  letI : LocallyCompactSpace euclideanInside := euclideanInside_isOpen.locallyCompactSpace
  letI : LocallyPathConnectedSpace euclideanInside :=
    euclideanInside_isOpen.locallyPathConnectedSpace
  letI : ConnectedSpace euclideanInside := isConnected_iff_connectedSpace.mp euclideanInside_isConnected
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  let K' : Set euclideanInside := (Subtype.val : euclideanInside → E) ⁻¹' K
  have hK' : IsCompact K' := Topology.IsInducing.subtypeVal.isCompact_preimage'
    hK (by rw [Subtype.range_val]; exact hKU)
  obtain ⟨V, _, hVc, _, hKV, hVcompact⟩ :=
    DifferentialGeometry.exists_isOpen_isConnected_isCompact_closure_superset
      (⟨a, ha⟩ : euclideanInside) hK'
  let L : Set E := Subtype.val '' closure V
  have hL : IsCompact L := hVcompact.image continuous_subtype_val
  have hLc : IsConnected L := hVc.closure.image _ continuous_subtype_val.continuousOn
  have hLU : L ⊆ euclideanInside := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hKL : K ⊆ L := by
    intro x hx
    exact ⟨⟨x, hKU hx⟩, subset_closure (hKV hx), rfl⟩
  obtain ⟨B, hB, hLB, hBU, hBW⟩ :=
    engulf_connected_compact_in_neighborhood L hL hLc hLU W hWo hEW
  exact ⟨B, hB, hKL.trans hLB, hBU, hBW⟩

structure InnerBall where
  carrier : Set E
  pl : IsPLBall 3 carrier
  inside : carrier ⊆ euclideanInside

/-- A strict nested exhaustion by actual closed PL balls, with every
frontier in the prescribed neighborhood at that same index. -/
theorem exists_nested_PL_ball_exhaustion_in_neighborhoods
    (W : ℕ → Set E) (hWo : ∀ n, IsOpen (W n))
    (hEW : ∀ n, range boundaryEmbedding ⊆ W n) :
    ∃ B : ℕ → Set E,
      (∀ n, IsPLBall 3 (B n)) ∧
      (∀ n, B n ⊆ euclideanInside) ∧
      (∀ n, B n ⊆ interior (B (n + 1))) ∧
      (⋃ n, interior (B n)) = euclideanInside ∧
      (∀ n, frontier (B n) ⊆ W n) ∧
      ∀ K : Set E, IsCompact K → K ⊆ euclideanInside →
        ∃ n, K ⊆ interior (B n) := by
  classical
  letI : LocallyCompactSpace euclideanInside := euclideanInside_isOpen.locallyCompactSpace
  let A : CompactExhaustion euclideanInside := CompactExhaustion.choice euclideanInside
  let core (n : ℕ) : Set E := Subtype.val '' A n
  have hc (n : ℕ) : IsCompact (core n) := (A.isCompact n).image continuous_subtype_val
  have hi (n : ℕ) : core n ⊆ euclideanInside := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  choose pick hpickPL hpickContains hpickInside hpickFront using
    fun (K : Set E) (hK : IsCompact K) (hKU : K ⊆ euclideanInside) (n : ℕ) =>
      engulf_compact_in_neighborhood K hK hKU (W n) (hWo n) (hEW n)
  let seed : InnerBall :=
    ⟨pick (core 0) (hc 0) (hi 0) 0, hpickPL _ _ _ _, hpickInside _ _ _ _⟩
  let step (n : ℕ) (b : InnerBall) : InnerBall :=
    ⟨pick (b.carrier ∪ core (n + 1))
        (b.pl.isPolyhedron.isCompact.union (hc (n + 1)))
        (union_subset b.inside (hi (n + 1))) (n + 1),
      hpickPL _ _ _ _, hpickInside _ _ _ _⟩
  have hstep (n : ℕ) (b : InnerBall) :
      b.carrier ∪ core (n + 1) ⊆ interior (step n b).carrier :=
    hpickContains _ _ _ _
  have hstepFront (n : ℕ) (b : InnerBall) : frontier (step n b).carrier ⊆ W (n + 1) :=
    hpickFront _ _ _ _
  let seq : ℕ → InnerBall := Nat.rec seed (fun n b => step n b)
  have hnested (n : ℕ) : (seq n).carrier ⊆ interior (seq (n + 1)).carrier :=
    subset_union_left.trans (hstep n (seq n))
  have hcore (n : ℕ) : core n ⊆ interior (seq n).carrier := by
    cases n with
    | zero => exact hpickContains _ _ _ _
    | succ n => exact subset_union_right.trans (hstep n (seq n))
  have hfront (n : ℕ) : frontier (seq n).carrier ⊆ W n := by
    cases n with
    | zero => exact hpickFront _ _ _ _
    | succ n => exact hstepFront n (seq n)
  refine ⟨fun n => (seq n).carrier, (fun n => (seq n).pl),
    (fun n => (seq n).inside), hnested, ?_, hfront, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (seq n).inside (interior_subset hn)
    · intro x hx
      obtain ⟨n, hn⟩ := A.exists_mem (⟨x, hx⟩ : euclideanInside)
      exact mem_iUnion.mpr ⟨n, hcore n ⟨⟨x, hx⟩, hn, rfl⟩⟩
  · intro K hK hKU
    have hK' : IsCompact ((Subtype.val : euclideanInside → E) ⁻¹' K) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage'
        hK (by rw [Subtype.range_val]; exact hKU)
    obtain ⟨n, hn⟩ := A.exists_superset_of_isCompact hK'
    refine ⟨n, ?_⟩
    intro x hx
    exact hcore n ⟨⟨x, hKU hx⟩, hn hx, rfl⟩

/-- In particular, the frontier at stage n can be forced into the given
positive metric tolerance around the literal original embedded sphere. -/
theorem exists_nested_PL_ball_exhaustion_with_frontier_control
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    ∃ B : ℕ → Set E,
      (∀ n, IsPLBall 3 (B n)) ∧
      (∀ n, B n ⊆ euclideanInside) ∧
      (∀ n, B n ⊆ interior (B (n + 1))) ∧
      (⋃ n, interior (B n)) = euclideanInside ∧
      (∀ n, frontier (B n) ⊆ thickening (δ n) (range boundaryEmbedding)) ∧
      ∀ K : Set E, IsCompact K → K ⊆ euclideanInside →
        ∃ n, K ⊆ interior (B n) :=
  exists_nested_PL_ball_exhaustion_in_neighborhoods
    (fun n => thickening (δ n) (range boundaryEmbedding))
    (fun _ => isOpen_thickening) (fun n => self_subset_thickening (hδ n) _)

end RauzyN4.BingOriginalInsideExhaustion

end
end OriginBingOriginalInsideExhaustion
