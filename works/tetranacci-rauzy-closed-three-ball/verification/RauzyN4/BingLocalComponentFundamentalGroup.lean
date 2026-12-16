import RauzyN4.BingSmallSquareFilling

/-!
Research candidate, pending native validation and independent review.
This module is not part of the current B14 48-module scope.

The original small-circle filling condition supplies an actual disk inside
the larger ball.  Its connected image and its original boundary anchor put
the entire disk in the same larger component.  Thus one radius chosen
before every center and component kills their actual fundamental-group
inclusions.  No local pi-one certificate is an input.
-/

noncomputable section

open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingLocalComponentFundamentalGroup

variable {Y : Type*} [MetricSpace Y]

/-- The literal subtype inclusion between two concentric local components
of the same original metric subset. -/
def componentBallInclusion (U : Set Y) (c x : Y) {delta epsilon : ℝ}
    (hde : delta ≤ epsilon) :
    C(connectedComponentIn (U ∩ ball c delta) x,
      connectedComponentIn (U ∩ ball c epsilon) x) :=
  ⟨Set.inclusion (connectedComponentIn_mono x
      (fun _ hy => ⟨hy.1, lt_of_lt_of_le hy.2 hde⟩)), continuous_inclusion _⟩

/-- A single radius, chosen before the center, component, basepoint and
loop class, annihilates the actual local-component fundamental-group map. -/
theorem exists_uniform_component_ball_fundamentalGroup_map_eq_one
    {U : Set Y} (hU : BingCircleControl.SmallCircleFilling U)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (delta : ℝ) (hde : delta ≤ epsilon), 0 < delta ∧
      ∀ c x : Y, ∀ b : ↥(connectedComponentIn (U ∩ ball c delta) x),
        ∀ g : FundamentalGroup ↥(connectedComponentIn (U ∩ ball c delta) x) b,
          FundamentalGroup.map (componentBallInclusion U c x hde) b g = 1 := by
  obtain ⟨delta, hd, hde, hfill⟩ :=
    BingCircleControl.uniform_ball_filling hU epsilon hepsilon
  refine ⟨delta, hde, hd, ?_⟩
  intro c x b g
  let T₀ : Set Y := connectedComponentIn (U ∩ ball c delta) x
  let T₁ : Set Y := connectedComponentIn (U ∩ ball c epsilon) x
  let i : C(T₀, T₁) := componentBallInclusion U c x hde
  let v₀ : C(T₀, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  apply Path.Homotopic.Quotient.eq.mpr
  let gamma : C(PathDisk.Sphere, Y) := v₀.comp (PathDisk.boundaryLoop p)
  have hgamma₀ : range gamma ⊆ T₀ := by
    rintro y ⟨z, rfl⟩
    exact (PathDisk.boundaryLoop p z).property
  have hgamma : range gamma ⊆ U ∩ ball c delta :=
    hgamma₀.trans (connectedComponentIn_subset _ _)
  obtain ⟨D, htrace, hD⟩ := hfill c gamma hgamma
  have hT : T₀ ⊆ T₁ := connectedComponentIn_mono x
    (fun _ hy => ⟨hy.1, lt_of_lt_of_le hy.2 hde⟩)
  have hDcomponent : range D ⊆ T₁ :=
    BingCircleControl.disk_subset_component_of_boundary
      gamma D htrace hD (hgamma₀.trans hT)
  let D' : C(PathDisk.Disk, T₁) :=
    ⟨fun z => ⟨D z, hDcomponent ⟨z, rfl⟩⟩, D.continuous.subtype_mk _⟩
  have htrace' : D'.comp
      (ContinuousMap.inclusion Metric.sphere_subset_closedBall) =
        PathDisk.boundaryLoop (p.map i.continuous) := by
    ext z
    have hDz := congrArg (fun f : C(PathDisk.Sphere, Y) => f z) htrace
    have hmap := congrArg (fun f : C(PathDisk.Sphere, T₁) => (f z : Y))
      (BingSmallSquareFilling.boundaryLoop_map i p)
    exact hDz.trans hmap.symm
  exact BingSmallSquareFilling.path_homotopic_refl_of_boundaryLoop_nullhomotopic
    (p.map i.continuous)
    (nullhomotopic_of_exists_continuous_closedBall (by norm_num : (0 : ℝ) ≤ 1)
      ⟨D', htrace'⟩)

end RauzyN4.BingLocalComponentFundamentalGroup
