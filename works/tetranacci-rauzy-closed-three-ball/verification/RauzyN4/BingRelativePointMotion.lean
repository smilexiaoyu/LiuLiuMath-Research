import DifferentialGeometry.Topology.PiecewiseLinear.AmbientPointMove
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
  Relative point motion in the ambient three-space.

  The first theorem is just the open-orbit argument from `AmbientPointMove`,
  packaged with `IsConnected` rather than its weaker `IsPreconnected`
  hypothesis.  The two finite-set corollaries use that a ball minus a finite
  set is the image of the complement of a finite set under a ball
  homeomorphism.  Thus old marked points may be kept fixed simply by putting
  them in the complement of the working open set.
-/

open Set Topology Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingRelativePointMotion

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma rank_three : 1 < Module.rank ℝ E3 := by
  apply Module.one_lt_rank_of_one_lt_finrank
  simp

/-- A PL ambient homeomorphism supported by an arbitrary open connected work
domain and taking one prescribed point to another. -/
theorem exists_supported_motion_of_open_connected
    {U : Set E3} (hU : IsOpen U) (hconn : IsConnected U)
    {x y : E3} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ g : E3 ≃ₜ E3,
      IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧ g x = y := by
  exact exists_isPLHomeomorphOn_map_point_eqOn_compl
    hU hconn.isPreconnected hx hy

/-- The same motion, with an explicit set of already protected points. -/
theorem exists_supported_motion_of_open_connected_fixed
    {U K : Set E3} (hU : IsOpen U) (hconn : IsConnected U)
    (hK : K ⊆ Uᶜ) {x y : E3} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ g : E3 ≃ₜ E3,
      IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
        EqOn g id K ∧ g x = y := by
  obtain ⟨g, hg, hfix, hxy⟩ :=
    exists_supported_motion_of_open_connected hU hconn hx hy
  exact ⟨g, hg, hfix, hfix.mono hK, hxy⟩

/- The finite-set path-connectedness lemma is most conveniently transported
   from the whole vector space by a homeomorphism onto the ball. -/
private theorem isPathConnected_ball_sdiff_finite
    (c : E3) {R : ℝ} (hR : 0 < R) {F : Set E3} (hF : F.Finite) :
    IsPathConnected (ball c R \ F) := by
  let b : E3 ≃ₜ ball c R :=
    Homeomorph.unitBall.trans
      (OpenPartialHomeomorph.unitBallBall c R hR).toHomeomorphSourceTarget
  let f : E3 → E3 := fun z => (b z : E3)
  have hf : Function.Injective f := by
    intro u v huv
    apply b.injective
    exact Subtype.ext huv
  let S : Set E3 := f ⁻¹' F
  have hS : S.Finite := by
    exact hF.preimage hf.injOn
  have hSC : IsPathConnected Sᶜ :=
    hS.countable.isPathConnected_compl_of_one_lt_rank rank_three
  have hfc : Continuous f :=
    continuous_subtype_val.comp b.continuous
  have hfrange : Set.range f = ball c R := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact (b u).property
    · intro hz
      obtain ⟨u, hu⟩ := b.surjective ⟨z, hz⟩
      refine ⟨u, ?_⟩
      exact congrArg Subtype.val hu
  have himage : f '' Sᶜ = ball c R \ F := by
    change f '' (f ⁻¹' F)ᶜ = ball c R \ F
    rw [image_compl_preimage, hfrange]
  rw [← himage]
  exact hSC.image hfc

/-- Supported motion in a ball after deleting any finite collection of
    anchors.  No quantitative bound is needed here; the local quantitative
    version is exposed separately below. -/
theorem exists_supported_motion_ball_sdiff_finite
    {c : E3} {R : ℝ} (hR : 0 < R) {F : Set E3} (hF : F.Finite)
    {x y : E3} (hx : x ∈ ball c R \ F) (hy : y ∈ ball c R \ F) :
    ∃ g : E3 ≃ₜ E3,
      IsPLHomeomorphOn g univ univ ∧
        EqOn g id (ball c R \ F)ᶜ ∧ g x = y := by
  apply exists_supported_motion_of_open_connected
  · exact isOpen_ball.sdiff hF.isClosed
  · exact (isPathConnected_ball_sdiff_finite c hR hF).isConnected
  · exact hx
  · exact hy

/-- Convenient `Finset`-level interface for callers carrying a finite list of
    protected anchors.  Positivity of the radius is recovered from the
    nonempty-ball hypothesis, so the caller need not pass it separately. -/
theorem exists_in_ball_avoiding
    (p : E3) (r : ℝ) (F : Finset E3) {x y : E3}
    (hx : x ∈ ball p r) (hy : y ∈ ball p r)
    (hxF : x ∉ F) (hyF : y ∉ F) :
    ∃ g : E3 ≃ₜ E3,
      g x = y ∧ EqOn g id (ball p r)ᶜ ∧ ∀ z ∈ F, g z = z := by
  have hr : 0 < r :=
    lt_of_le_of_lt dist_nonneg (mem_ball.mp hx)
  have hx' : x ∈ ball p r \ (F : Set E3) := by
    exact ⟨hx, by simpa using hxF⟩
  have hy' : y ∈ ball p r \ (F : Set E3) := by
    exact ⟨hy, by simpa using hyF⟩
  obtain ⟨g, _hg, hfix, hxy⟩ :=
    exists_supported_motion_ball_sdiff_finite (c := p) (R := r) hr
      F.finite_toSet hx' hy'
  refine ⟨g, hxy, ?_, ?_⟩
  · intro z hz
    apply hfix
    exact fun hz' => hz hz'.1
  · intro z hz
    apply hfix
    intro hz'
    exact hz'.2 (show z ∈ (F : Set E3) from hz)

/-- Whole-space version: a finite protected set can be avoided while moving
    any two points in its complement. -/
theorem exists_supported_motion_compl_finite
    {F : Set E3} (hF : F.Finite) {x y : E3}
    (hx : x ∉ F) (hy : y ∉ F) :
    ∃ g : E3 ≃ₜ E3,
      IsPLHomeomorphOn g univ univ ∧ EqOn g id F ∧ g x = y := by
  have hconn : IsConnected Fᶜ :=
    (hF.countable.isPathConnected_compl_of_one_lt_rank rank_three).isConnected
  obtain ⟨g, hg, hfix, hxy⟩ :=
    exists_supported_motion_of_open_connected
      hF.isClosed.isOpen_compl
      hconn
      hx hy
  refine ⟨g, hg, ?_, hxy⟩
  simpa only [compl_compl] using hfix

/-- The existing small supported move, with all of its useful control data
    re-exported under the same three-space namespace.  This is the interface
    used when a finite sequence of moves must stay in a prescribed work ball
    and converge by a summable displacement budget. -/
theorem exists_supported_short_motion
    {F U : Set E3} (hF : IsClosed F) (hU : IsOpen U) {p : E3}
    (hpU : p ∈ U) (hpF : p ∉ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U \ F ∧
      ∃ g : E3 ≃ₜ E3,
        IsPLHomeomorphOn g univ univ ∧ g p ≠ p ∧
          EqOn g id (ball p r)ᶜ ∧ EqOn g id F ∧ EqOn g id Uᶜ ∧
          ∀ z, dist (g z) z < ε := by
  exact exists_isPLHomeomorphOn_moves_point_dist_lt_eqOn
    hF hU hpU hpF hε

end
end RauzyN4.BingRelativePointMotion
