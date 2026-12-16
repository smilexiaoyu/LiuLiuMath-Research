import RauzyN4.FiniteSurfaceMap
import RauzyN4.AnnularEssentialLoop

/-!
The invariants of an actual normal annulus throughout elimination.
The fixed late loop is a continuous map into the actual target.  Every
stage carries its actual finite planar source and actual PL parameter;
no disk source, branch deletion, or embedded output is part of this data.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def FiniteSurfaceMap.carrierMap
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : FiniteSurfaceMap M) : C(D.domain, M) :=
  ⟨fun x => D x, D.continuousOn.domRestrict⟩

end RauzyN4.AnnularNormalization

namespace RauzyN4.AnnularElimination

open AnnularNormalization

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

structure Stage {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (Bd B W : Set M) (γ : C(Circle, M)) where
  map : FiniteSurfaceMap M
  param : (Fin 3 → ℝ) × ℝ → Plane
  param_pl : IsPLHomeomorphOn param Cylinder map.domain
  image_side : MapsTo (⇑map) map.domain W
  proper : map.domain ∩ (⇑map) ⁻¹' Bd = frontier map.domain
  locallyInjective : ∀ x ∈ map.domain, ∃ U ∈ 𝓝[map.domain] x, InjOn (⇑map) U
  fiber_le_two : ∀ y, (map.domain ∩ (⇑map) ⁻¹' {y}).encard ≤ 2
  normal : ∀ y ∈ doublePointSet (⇑map) map.domain,
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ map) (map.domain ∩ (⇑map) ⁻¹' e.source)
        (e '' (e.source ∩ Bd)) (e y)
  boundary_buffer : ∀ z ∈ (⇑map) '' frontier map.domain, B ∈ 𝓝[Bd] z
  late_exact : ∀ (z : Fin 3 → ℝ) (hz : z ∈ Circle), map (param (z, 1)) = γ ⟨z, hz⟩
  late_clean : ∀ z ∈ Circle,
    map.domain ∩ (⇑map) ⁻¹' {map (param (z, 1))} = {param (z, 1)}

namespace Stage

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Bd B W : Set M} {γ : C(Circle, M)}

theorem late_level_eq (S : Stage Bd B W γ) :
    AnnularEssentialLoop.levelMap S.param_pl S.map.carrierMap 1 = γ := by
  apply ContinuousMap.ext
  intro z
  change S.map (S.param ((z : Fin 3 → ℝ), 1)) = γ z
  exact S.late_exact z z.property

theorem late_nonnull (S : Stage Bd B W γ) (hγ : ¬ γ.Nullhomotopic) :
    ¬ (AnnularEssentialLoop.levelMap S.param_pl S.map.carrierMap 1).Nullhomotopic := by
  rwa [S.late_level_eq]

theorem late_mem_domain (S : Stage Bd B W γ) {z : Fin 3 → ℝ} (hz : z ∈ Circle) :
    S.param (z, 1) ∈ S.map.domain :=
  S.param_pl.bijOn.mapsTo ⟨hz, zero_le_one, le_rfl⟩

theorem late_unique (S : Stage Bd B W γ) {z : Fin 3 → ℝ} (hz : z ∈ Circle)
    {x : Plane} (hx : x ∈ S.map.domain)
    (heq : S.map x = S.map (S.param (z, 1))) : x = S.param (z, 1) :=
  mem_singleton_iff.mp ((S.late_clean z hz).subset ⟨hx, heq⟩)

theorem boundary_range_eq (S : Stage Bd B W γ) :
    range S.map.boundary = (⇑S.map) '' frontier S.map.domain := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem boundary_buffer_range (S : Stage Bd B W γ) :
    ∀ z ∈ range S.map.boundary, B ∈ 𝓝[Bd] z := by
  rw [S.boundary_range_eq]
  exact S.boundary_buffer

end Stage
end RauzyN4.AnnularElimination
