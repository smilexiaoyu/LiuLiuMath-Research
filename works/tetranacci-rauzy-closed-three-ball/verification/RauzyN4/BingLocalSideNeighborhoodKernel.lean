import RauzyN4.BingSphereNeighborhoodRetraction
import RauzyN4.BingSphereSidePush
import RauzyN4.BingEuclideanSphereChart
import RauzyN4.BingPointwiseLoopAnnulus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
Independent local candidate, 2026-11-18. NOT NATIVE VERIFIED.
Written only in shared Linux scratch; no Mac mutation or compilation.

The radius d is chosen before the arbitrary outer neighborhood W.
After W is supplied, only a thinner inner neighborhood V is chosen.
All loops sufficiently close to the original sphere and spatially small
at the fixed radius d contract in the selected side, in W, and in the
prescribed spatial ball.  W may avoid a compact protected side map.

The proof uses a fixed small neighborhood retraction and convex ambient
balls.  It does not assume uniform 1-ULC for an entire shrinking metric
tube or the complement of a protected map.  It does not produce a PL
separator, a compatible skeleton, or a small ambient homeomorphism.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingLocalSideNeighborhoodKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- Literal inclusion, keeping both the outer neighborhood and the
spatial ball explicit in the codomain. -/
def localInclusion (U : Set Space3) {V W : Set Space3}
    (hVW : V ⊆ W) {p : Space3} {d epsilon : ℝ} (hde : d ≤ epsilon) :
    C(↥(U ∩ V ∩ ball p d), ↥(U ∩ W ∩ ball p epsilon)) :=
  ⟨Set.inclusion (fun _ hx =>
      ⟨⟨hx.1.1, hVW hx.1.2⟩, ball_subset_ball hde hx.2⟩),
    continuous_inclusion _⟩

/-- A spatial radius is selected before every outer neighborhood.
In particular W can subsequently be chosen as a thin neighborhood of the
original sphere minus a disjoint compact protected set.

The fixed retraction sends the whole small convex ball into a small part
of the original sphere.  Thus its composition with an auxiliary close
side map contracts the factored loop without requiring any extra source
disk or any local-nullity premise. -/
theorem exists_uniform_local_side_neighborhood_kernel
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (d : ℝ) (hde : d ≤ epsilon), 0 < d ∧
      ∀ (W : Set Space3), IsOpen W → range e ⊆ W →
        ∃ (V : Set Space3) (hVW : V ⊆ W), IsOpen V ∧ range e ⊆ V ∧
          ∀ p ∈ range e,
            ∀ gamma : C(loopCircle,
                ↥(connectedComponentIn (range e)ᶜ a ∩ V ∩ ball p d)),
              ((localInclusion (connectedComponentIn (range e)ᶜ a) hVW hde).comp
                gamma).Nullhomotopic := by
  let U := connectedComponentIn (range e)ᶜ a
  have hScompact : IsCompact (range e) := isCompact_range e.continuous
  -- These choices depend only on the requested spatial scale, not on W.
  obtain ⟨N, hSN, r, hNo, hr, hsmall⟩ :=
    BingSphereNeighborhoodRetraction.exists_small_open_neighborhood_retraction
      e he (show 0 < epsilon / 8 by positivity)
  obtain ⟨rhoN, hrhoN, hNbuffer⟩ :=
    hScompact.exists_thickening_subset_open hNo hSN
  let d := min rhoN (epsilon / 8)
  have hd : 0 < d := lt_min hrhoN (by positivity)
  have hdN : d ≤ rhoN := min_le_left _ _
  have hdsmall : d ≤ epsilon / 8 := min_le_right _ _
  have hde : d ≤ epsilon := by linarith
  have hballN : ∀ p ∈ range e, ball p d ⊆ N := by
    intro p hp x hx
    apply hNbuffer
    exact mem_thickening_iff.mpr ⟨p, hp, (mem_ball.mp hx).trans_le hdN⟩
  refine ⟨d, hde, hd, ?_⟩
  intro W hWo hSW
  -- All remaining choices may depend on W, including how close V is to E.
  obtain ⟨rho, hrho, hWbuffer⟩ :=
    hScompact.exists_thickening_subset_open hWo hSW
  obtain ⟨R, hSR⟩ := hScompact.isBounded.subset_ball (0 : Space3)
  let K : Set Space3 := closedBall (0 : Space3) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hpaths : ∀ eta : ℝ, 0 < eta →
      ∃ s : ℝ, 0 < s ∧ s ≤ eta ∧
        ∀ p ∈ K, ∀ x y : Space3,
          x ∈ U ∩ ball p s → y ∈ U ∩ ball p s →
            JoinedIn (U ∩ ball p eta) x y := by
    intro eta heta
    obtain ⟨s, hs, hse, hj⟩ :=
      BingEuclideanSphereChart.exists_uniform_small_component_paths_near_compact
        e he K hK heta
    refine ⟨s, hs, hse, ?_⟩
    intro p hp x y hx hy
    obtain ⟨q, hq⟩ := hj p hp a x y ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
    exact ⟨q, fun t => ⟨(hq t).2, (hq t).1⟩⟩
  have hfillU : BingCircleControl.SmallCircleFilling U :=
    BingCircleControl.component_small_circle_filling hfill a
  let b := min (rho / 2) (epsilon / 4)
  have hb : 0 < b := lt_min (half_pos hrho) (by positivity)
  have hbW : b ≤ rho / 2 := min_le_left _ _
  have hbsmall : b ≤ epsilon / 4 := min_le_right _ _
  obtain ⟨tau, htau, _htaub, hannulus⟩ :=
    BingPointwiseLoopAnnulus.exists_uniform_pointwise_close_loop_homotopy
      hpaths hfillU hb
  let kappa := min (tau / 2) (min (rho / 2) (epsilon / 8))
  have hkappa : 0 < kappa :=
    lt_min (half_pos htau) (lt_min (half_pos hrho) (by positivity))
  have hkappatau : kappa ≤ tau / 2 := min_le_left _ _
  have hkappaW : kappa ≤ rho / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hkappasmall : kappa ≤ epsilon / 8 :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨F, hFU, hFclose⟩ :=
    BingSphereSidePush.exists_sphere_map_into_component e he a ha hfill hkappa
  have hFUW : range F ⊆ U ∩ W := by
    rintro y ⟨q, rfl⟩
    refine ⟨hFU ⟨q, rfl⟩, hWbuffer ?_⟩
    apply mem_thickening_iff.mpr
    refine ⟨e q, ⟨q, rfl⟩, ?_⟩
    have hq := (hFclose q).trans_le hkappaW
    linarith
  -- Restrict this same r; do not replace it by a W-dependent retraction.
  let L : Set N := {x | dist (e (r x)) (x : Space3) < tau / 2}
  have hLo : IsOpen L :=
    isOpen_lt ((e.continuous.comp r.continuous).dist continuous_subtype_val)
      continuous_const
  let V₀ : Set Space3 := Subtype.val '' L
  have hV₀o : IsOpen V₀ := hNo.isOpenMap_subtype_val L hLo
  have hV₀N : V₀ ⊆ N := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hSV₀ : range e ⊆ V₀ := by
    rintro x ⟨q, rfl⟩
    refine ⟨⟨e q, hSN ⟨q, rfl⟩⟩, ?_, rfl⟩
    change dist (e (r ⟨e q, hSN ⟨q, rfl⟩⟩)) (e q) < tau / 2
    simpa only [hr q, dist_self] using half_pos htau
  let V : Set Space3 := V₀ ∩ ball (0 : Space3) R ∩ thickening (rho / 2) (range e)
  have hVo : IsOpen V := (hV₀o.inter isOpen_ball).inter isOpen_thickening
  have hSV : range e ⊆ V := fun x hx =>
    ⟨⟨hSV₀ hx, hSR hx⟩, self_subset_thickening (half_pos hrho) (range e) hx⟩
  have hVN : V ⊆ N := fun _ hx => hV₀N hx.1.1
  have hVW : V ⊆ W := by
    intro x hx
    exact hWbuffer (thickening_mono (by linarith : rho / 2 ≤ rho) (range e) hx.2)
  have hproj : ∀ x : V,
      dist (e (r ⟨(x : Space3), hVN x.property⟩)) (x : Space3) < tau / 2 := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := hx.1.1
    exact hy
  refine ⟨V, hVW, hVo, hSV, ?_⟩
  intro p hp gamma
  let j : C(↥(U ∩ V ∩ ball p d), N) :=
    ⟨fun x => ⟨(x : Space3), hVN x.property.1.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  let mu : C(loopCircle, SourceSphere) := r.comp (j.comp gamma)
  let gamma0 : C(loopCircle, Space3) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U ∩ V ∩ ball p d), Space3)).comp gamma
  let gamma1 : C(loopCircle, Space3) := F.comp mu
  have hgamma0 : range gamma0 ⊆ U ∩ K := by
    rintro y ⟨z, rfl⟩
    exact ⟨(gamma z).property.1.1,
      ball_subset_closedBall (gamma z).property.1.2.1.2⟩
  have hgamma1 : range gamma1 ⊆ U := by
    rintro y ⟨z, rfl⟩
    exact hFU ⟨mu z, rfl⟩
  have hnear : ∀ z, dist (gamma0 z) (gamma1 z) < tau := by
    intro z
    let x : V := ⟨(gamma z : Space3), (gamma z).property.1.2⟩
    have hpx := hproj x
    have hFx := (hFclose (mu z)).trans_le hkappatau
    have htri := dist_triangle (gamma1 z) (e (mu z)) (gamma0 z)
    change dist (e (mu z)) (gamma0 z) < tau / 2 at hpx
    change dist (gamma1 z) (e (mu z)) < tau / 2 at hFx
    rw [dist_comm]
    linarith
  obtain ⟨H, hH⟩ := hannulus gamma0 gamma1 hgamma0 hgamma1 hnear
  have hHT : ∀ z : unitInterval × loopCircle, H z ∈ U ∩ W ∩ ball p epsilon := by
    intro z
    have hstep := (hH z).2
    refine ⟨⟨(hH z).1, ?_⟩, ?_⟩
    · apply hWbuffer
      obtain ⟨s, hs, hgs⟩ := mem_thickening_iff.mp (gamma z.2).property.1.2.2
      apply mem_thickening_iff.mpr
      refine ⟨s, hs, ?_⟩
      change dist (gamma0 z.2) s < rho / 2 at hgs
      have htri := dist_triangle (H z) (gamma0 z.2) s
      linarith
    · have hgp : dist (gamma0 z.2) p < d := (gamma z.2).property.2
      have htri := dist_triangle (H z) (gamma0 z.2) p
      change dist (H z) p < epsilon
      linarith
  -- The entire convex ball lies in the fixed N.  This supplies an actual
  -- contraction of the factored loop, with controlled spatial image.
  let jBall : C(↥(ball p d), N) :=
    ⟨Set.inclusion (hballN p hp), continuous_inclusion _⟩
  let FB : C(↥(ball p d), Space3) := F.comp (r.comp jBall)
  have hFB : ∀ x : ↥(ball p d), FB x ∈ U ∩ W ∩ ball p epsilon := by
    intro x
    refine ⟨hFUW ⟨r (jBall x), rfl⟩, ?_⟩
    have hF := (hFclose (r (jBall x))).trans_le hkappasmall
    have hrx := hsmall (jBall x)
    have hxp : dist (x : Space3) p < d := x.property
    have ht₁ := dist_triangle (FB x) (e (r (jBall x))) (x : Space3)
    have ht₂ := dist_triangle (FB x) (x : Space3) p
    change dist (FB x) (e (r (jBall x))) < epsilon / 8 at hF
    change dist (e (r (jBall x))) (x : Space3) < epsilon / 8 at hrx
    change dist (FB x) p < epsilon
    linarith
  let FB' : C(↥(ball p d), ↥(U ∩ W ∩ ball p epsilon)) :=
    ⟨fun x => ⟨FB x, hFB x⟩, FB.continuous.subtype_mk _⟩
  let gammaBall : C(loopCircle, ↥(ball p d)) :=
    ⟨fun z => ⟨gamma0 z, (gamma z).property.2⟩, gamma0.continuous.subtype_mk _⟩
  let H' : ((localInclusion U hVW hde).comp gamma).Homotopy (FB'.comp gammaBall) :=
    { toFun := fun z => ⟨H z, hHT z⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun z => Subtype.ext (H.apply_zero z)
      map_one_left := fun z => Subtype.ext (H.apply_one z) }
  letI : ContractibleSpace ↥(ball p d) :=
    (convex_ball p d).contractibleSpace ⟨p, mem_ball_self hd⟩
  have hgammaBall : gammaBall.Nullhomotopic := by
    have hn := (id_nullhomotopic ↥(ball p d)).comp_left gammaBall
    change gammaBall.Nullhomotopic at hn
    exact hn
  obtain ⟨q, hq⟩ := hgammaBall.comp_right FB'
  exact ⟨q, (show ((localInclusion U hVW hde).comp gamma).Homotopic
    (FB'.comp gammaBall) from ⟨H'⟩).trans hq⟩

end RauzyN4.BingLocalSideNeighborhoodKernel
