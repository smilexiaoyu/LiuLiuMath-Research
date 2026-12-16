import RauzyN4.BingSideNeighborhoodMap
import RauzyN4.BingControlledLoopAnnulus
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
Independent G1 research, 2026-11-17. NOT NATIVE VERIFIED.
Not part of the current 24-module checkpoint scope.

This candidate is an integration consumer of the separately developed
actual controlled-loop-annulus theorem.  All these research dependencies
must be natively verified together before any acceptance claim.

The final theorem takes only the original wild sphere embedding, an
actual complementary point, the original whole-complement small-circle
condition and an open neighborhood W of the original sphere.  It chooses
one open V containing the sphere, before every loop or fundamental-group
element, such that inclusion U intersection V -> U intersection W kills
the original fundamental group.

The proof constructs a close V -> S^2 -> U factorization, then uses actual
small-path and circle-filling annuli to compare each loop with its factored
loop.  Actual simply-connectedness of the standard S^2 kills the latter.
There is no input pi_1-kernel, candidate close side map, or annular homotopy.

This is a precursor to essential PL-disk compression.  It does not itself
produce a genus-zero separator or controlled ambient homeomorphisms.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingSideNeighborhoodKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- The literal inclusion of two neighborhoods in the same original set. -/
def interInclusion (U : Set Space3) {V W : Set Space3} (hVW : V ⊆ W) :
    C(↥(U ∩ V), ↥(U ∩ W)) :=
  ⟨Set.inclusion (fun _ hx => ⟨hx.1, hVW hx.2⟩), continuous_inclusion _⟩

/-- Actual standard-sphere simply-connectedness is supplied by the
stereographic/Van-Kampen producer, not retained as a certificate premise. -/
theorem source_sphere_loop_nullhomotopic (gamma : C(loopCircle, SourceSphere)) :
    gamma.Nullhomotopic := by
  letI : SimplyConnectedSpace SourceSphere := sphereTwoSimplyConnectedSpace
  let p := circleToPath (⟨gamma, rfl⟩ : basedCircleLoop (gamma 0))
  have hp : p.Homotopic (Path.refl (gamma 0)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have heq : pathToCircle p = gamma :=
    congrArg Subtype.val ((basedPathCircleHomeomorph (gamma 0)).apply_symm_apply
      (⟨gamma, rfl⟩ : basedCircleLoop (gamma 0)))
  have hn := (pathToCircle_nullhomotopic_iff p).mpr hp
  rwa [heq] at hn

/-- One actual neighborhood works before every entire free loop. -/
theorem exists_neighborhood_all_side_loops_nullhomotopic
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {W : Set Space3} (hWo : IsOpen W) (hSW : range e ⊆ W) :
    ∃ (V : Set Space3) (hVW : V ⊆ W), IsOpen V ∧ range e ⊆ V ∧
      ∀ gamma : C(loopCircle, ↥(connectedComponentIn (range e)ᶜ a ∩ V)),
        ((interInclusion (connectedComponentIn (range e)ᶜ a) hVW).comp gamma).Nullhomotopic := by
  let U := connectedComponentIn (range e)ᶜ a
  have hScompact : IsCompact (range e) := isCompact_range e.continuous
  obtain ⟨rho, hrho, hbuffer⟩ := hScompact.exists_thickening_subset_open hWo hSW
  obtain ⟨R, hSR⟩ := hScompact.isBounded.subset_ball (0 : Space3)
  let K : Set Space3 := closedBall (0 : Space3) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hpaths : ∀ eta : ℝ, 0 < eta →
      ∃ d : ℝ, 0 < d ∧ d ≤ eta ∧
        ∀ p ∈ K, ∀ x y : Space3,
          x ∈ U ∩ ball p d → y ∈ U ∩ ball p d →
            JoinedIn (U ∩ ball p eta) x y := by
    intro eta heta
    obtain ⟨d, hd, hde, hj⟩ :=
      BingEuclideanSphereChart.exists_uniform_small_component_paths_near_compact
        e he K hK heta
    refine ⟨d, hd, hde, ?_⟩
    intro p hp x y hx hy
    obtain ⟨q, hq⟩ := hj p hp a x y ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
    exact ⟨q, fun t => ⟨(hq t).2, (hq t).1⟩⟩
  have hfillU : BingCircleControl.SmallCircleFilling U :=
    BingCircleControl.component_small_circle_filling hfill a
  obtain ⟨delta, hd, _hde, hannulus⟩ :=
    BingControlledLoopAnnulus.exists_uniform_close_loop_homotopy hpaths hfillU
      (half_pos hrho)
  let W₀ : Set Space3 := ball (0 : Space3) R ∩ thickening (rho / 2) (range e)
  have hW₀o : IsOpen W₀ := isOpen_ball.inter isOpen_thickening
  have hSW₀ : range e ⊆ W₀ :=
    fun x hx => ⟨hSR hx, self_subset_thickening (half_pos hrho) (range e) hx⟩
  have hW₀W : W₀ ⊆ W := by
    intro x hx
    exact hbuffer (thickening_mono (by linarith : rho / 2 ≤ rho) (range e) hx.2)
  obtain ⟨V, hSV, r, F, hVo, hVW₀, _hr, hFUW₀, hclose⟩ :=
    BingSideNeighborhoodMap.exists_factored_side_map_in_neighborhood
      e he a ha hfill hW₀o hSW₀ hd
  have hVW : V ⊆ W := hVW₀.trans hW₀W
  refine ⟨V, hVW, hVo, hSV, ?_⟩
  intro gamma
  let j : C(↥(U ∩ V), V) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  let mu : C(loopCircle, SourceSphere) := r.comp (j.comp gamma)
  let gamma0 : C(loopCircle, Space3) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U ∩ V), Space3)).comp gamma
  let gamma1 : C(loopCircle, Space3) := F.comp mu
  have hgamma0 : range gamma0 ⊆ U ∩ K := by
    rintro y ⟨z, rfl⟩
    exact ⟨(gamma z).property.1,
      ball_subset_closedBall (hVW₀ (gamma z).property.2).1⟩
  have hgamma1 : range gamma1 ⊆ U := by
    rintro y ⟨z, rfl⟩
    exact (hFUW₀ ⟨mu z, rfl⟩).1
  have hnear : ∀ z, dist (gamma0 z) (gamma1 z) < delta := by
    intro z
    rw [dist_comm]
    exact hclose (j (gamma z))
  obtain ⟨H, hH⟩ := hannulus gamma0 gamma1 hgamma0 hgamma1 hnear
  have hHT : ∀ z : unitInterval × loopCircle, H z ∈ U ∩ W := by
    intro z
    refine ⟨(hH z).1, hbuffer ?_⟩
    obtain ⟨y, hy, hHy⟩ := mem_thickening_iff.mp (hH z).2
    obtain ⟨theta, rfl⟩ := hy
    obtain ⟨s, hs, hys⟩ := mem_thickening_iff.mp
      (hVW₀ (gamma theta).property.2).2
    apply mem_thickening_iff.mpr
    refine ⟨s, hs, ?_⟩
    change dist (gamma0 theta) s < rho / 2 at hys
    have ht := dist_triangle (H z) (gamma0 theta) s
    linarith
  let F' : C(SourceSphere, ↥(U ∩ W)) :=
    ⟨fun q => ⟨F q, (hFUW₀ ⟨q, rfl⟩).1, hW₀W (hFUW₀ ⟨q, rfl⟩).2⟩,
      F.continuous.subtype_mk _⟩
  let H' : ((interInclusion U hVW).comp gamma).Homotopy (F'.comp mu) :=
    { toFun := fun z => ⟨H z, hHT z⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun z => Subtype.ext (H.apply_zero z)
      map_one_left := fun z => Subtype.ext (H.apply_one z) }
  obtain ⟨p, hp⟩ := (source_sphere_loop_nullhomotopic mu).comp_right F'
  exact ⟨p, (show ((interInclusion U hVW).comp gamma).Homotopic (F'.comp mu)
    from ⟨H'⟩).trans hp⟩

/-- The actual original fundamental-group inclusion is zero.  The
neighborhood is selected before every basepoint and every group element. -/
theorem exists_neighborhood_side_fundamentalGroup_map_eq_one
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {W : Set Space3} (hWo : IsOpen W) (hSW : range e ⊆ W) :
    ∃ (V : Set Space3) (hVW : V ⊆ W), IsOpen V ∧ range e ⊆ V ∧
      ∀ x : ↥(connectedComponentIn (range e)ᶜ a ∩ V),
        ∀ g : FundamentalGroup ↥(connectedComponentIn (range e)ᶜ a ∩ V) x,
          FundamentalGroup.map
            (interInclusion (connectedComponentIn (range e)ᶜ a) hVW) x g = 1 := by
  obtain ⟨V, hVW, hVo, hSV, hloops⟩ :=
    exists_neighborhood_all_side_loops_nullhomotopic e he a ha hfill hWo hSW
  refine ⟨V, hVW, hVo, hSV, ?_⟩
  intro x g
  let i := interInclusion (connectedComponentIn (range e)ᶜ a) hVW
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  apply Path.Homotopic.Quotient.eq.mpr
  apply (pathToCircle_nullhomotopic_iff (p.map i.continuous)).mp
  rw [pathToCircle_natural]
  exact hloops (pathToCircle p)

end RauzyN4.BingSideNeighborhoodKernel
