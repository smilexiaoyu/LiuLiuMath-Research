import RauzyN4.FiniteSurfaceMap

/-! Intrinsic normal-crossing germs are transported by actual
whole-fiber equality near the target point. -/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularChartedNormalGerms

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem chart_fiber_eq
    {M : Type u} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (f : Plane → M) (P : Set Plane) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ e.target) :
    (P ∩ f ⁻¹' e.source) ∩ (e ∘ f) ⁻¹' {z} = P ∩ f ⁻¹' {e.symm z} := by
  ext x
  constructor
  · rintro ⟨⟨hx, hxsrc⟩, hxz⟩
    refine ⟨hx, ?_⟩
    change f x = e.symm z
    have hxz' : e (f x) = z := hxz
    rw [← hxz', e.left_inv hxsrc]
  · rintro ⟨hx, hxz⟩
    have hxz' : f x = e.symm z := hxz
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · change f x ∈ e.source
      rw [hxz']
      exact e.map_target hz
    · change e (f x) = z
      rw [hxz', e.right_inv hz]

theorem normal_of_eventually_eq_fiber
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {f g : Plane → M} {P Q : Set Plane} {Bd : Set M} {y : M}
    (hg : ContinuousOn g Q)
    (hfib : ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} = Q ∩ g ⁻¹' {z})
    (hold : ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ f) (P ∩ f ⁻¹' e.source)
        (e '' (e.source ∩ Bd)) (e y)) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ g) (Q ∩ g ⁻¹' e.source)
        (e '' (e.source ∩ Bd)) (e y) := by
  obtain ⟨e, he, hye, hnormal⟩ := hold
  have hsymm : ContinuousAt e.symm (e y) := e.continuousAt_symm (e.map_source hye)
  have hfib' : ∀ᶠ z in 𝓝 (e y),
      P ∩ f ⁻¹' {e.symm z} = Q ∩ g ⁻¹' {e.symm z} := by
    have ht : Filter.Tendsto e.symm (𝓝 (e y)) (𝓝 (e.symm (e y))) := hsymm
    have hfib₀ : ∀ᶠ z in 𝓝 (e.symm (e y)),
        P ∩ f ⁻¹' {z} = Q ∩ g ⁻¹' {z} := by
      rw [e.left_inv hye]
      exact hfib
    exact ht.eventually hfib₀
  have hchartfib : ∀ᶠ z in 𝓝 (e y),
      (P ∩ f ⁻¹' e.source) ∩ (e ∘ f) ⁻¹' {z} =
        (Q ∩ g ⁻¹' e.source) ∩ (e ∘ g) ⁻¹' {z} := by
    filter_upwards [hfib', e.open_target.mem_nhds (e.map_source hye)] with z hz hzt
    rw [chart_fiber_eq e f P hzt, chart_fiber_eq e g Q hzt]
    exact hz
  have hgchart : ContinuousOn (e ∘ g) (Q ∩ g ⁻¹' e.source) :=
    e.continuousOn.comp (hg.mono inter_subset_left) (fun x hx => hx.2)
  exact ⟨e, he, hye, hnormal.of_eventually_eq_fiber hgchart hchartfib⟩

end RauzyN4.AnnularChartedNormalGerms
