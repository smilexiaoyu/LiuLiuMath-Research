import RauzyN4.BingUniversalCover
import RauzyN4.BingSphereNullityCore
import Mathlib.Topology.Homotopy.Contractible

/-!
Research integration candidate, pending native validation and independent review.
This revision uses the actual own universal-cover and sphere-nullity proof ports;
it imports neither of the missing original DG CoveringMap/SphereNullity objects.
The public hypotheses and conclusions are unchanged from the original candidate.
The current B14 scope is unchanged.
-/

noncomputable section

open ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology

universe u

namespace RauzyN4.BingLocalHomologySphereNullity

/-- The actual local Hurewicz bridge.  The H2 map dies in the middle space;
the fundamental-group map dies in the outer space, whose actual universal
cover receives a genuine lift.  The resulting full homotopy is projected
back to the original outer space, which need not be simply connected. -/
theorem nullhomotopic_comp_of_homology_two_map_eq_zero_and_fundamentalGroup_map_eq_one
    {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    [ConnectedSpace C] [LocallyPathConnectedSpace C]
    [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace C]
    (i : C(A, B)) (j : C(B, C)) (b : B)
    (hH₂ : integralSingularHomologyMap 2 i = 0)
    (hπ₁ : ∀ g : FundamentalGroup B b, FundamentalGroup.map j b g = 1)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, A)) :
    (j.comp (i.comp f)).Nullhomotopic := by
  obtain ⟨Y, tY, hY⟩ :=
    RauzyN4.BingUniversalCover.exists_simply_connected_cover C (j b)
  letI : TopologicalSpace Y := tY
  obtain ⟨p, y₀, hSC, hcov, hbase⟩ := hY
  letI : SimplyConnectedSpace Y := hSC
  have hrange : (FundamentalGroup.map j b).range ≤
      (FundamentalGroup.mapOfEq p hbase).range := by
    rintro y ⟨g, rfl⟩
    rw [hπ₁ g]
    exact (FundamentalGroup.mapOfEq p hbase).range.one_mem
  obtain ⟨J, ⟨hJbase, hJproj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts_of_range_le hbase hrange
  have hmap : integralSingularHomologyMap 2
      ((J.comp (i.comp f)).comp (liftedHomotopySphereDown.{u} 1)) = 0 := by
    change integralSingularHomologyMap 2
      (J.comp (i.comp (f.comp (liftedHomotopySphereDown.{u} 1)))) = 0
    rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_comp, hH₂]
    ext c
    simp
  have hnull : (J.comp (i.comp f)).Nullhomotopic :=
    RauzyN4.BingSphereNullityCore.nullhomotopic_of_induced_second_homology_map_eq_zero
      (J.comp (i.comp f)) hmap
  have hprojected := hnull.comp_right p
  have hmaps : p.comp (J.comp (i.comp f)) = j.comp (i.comp f) := by
    ext z
    exact congrFun hJproj (i (f z))
  rw [hmaps] at hprojected
  exact hprojected

/-- Actual H2 vanishing in the small space and a zero fundamental-group map
give a full nullhomotopy in the original larger space. -/
theorem nullhomotopic_comp_of_homology_two_eq_zero_and_fundamentalGroup_map_eq_one
    {B C : Type u} [TopologicalSpace B] [TopologicalSpace C]
    [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    [ConnectedSpace C] [LocallyPathConnectedSpace C]
    [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace C]
    (j : C(B, C)) (b : B)
    (hH₂ : ∀ c : integralSingularHomology 2 B, c = 0)
    (hπ₁ : ∀ g : FundamentalGroup B b, FundamentalGroup.map j b g = 1)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, B)) :
    (j.comp f).Nullhomotopic := by
  have hid : integralSingularHomologyMap 2 (ContinuousMap.id B) = 0 := by
    ext c
    exact hH₂ _
  simpa only [ContinuousMap.id_comp] using
    (nullhomotopic_comp_of_homology_two_map_eq_zero_and_fundamentalGroup_map_eq_one
      (ContinuousMap.id B) j b hid hπ₁ f)

end RauzyN4.BingLocalHomologySphereNullity
