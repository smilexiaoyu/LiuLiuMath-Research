import RauzyN4.MixedTraceComponentSources

/-! Return the mixed-trace normal reconstruction to the original U and b.

The chart inverse is an actual continuous map and its basepoint path is
constant. Component generators and the finite supplementary loop list are
mapped by that same homomorphism. Surjectivity is produced from the fixed
chart homeomorphism rather than added as a premise.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedTraceOriginalSources

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage MixedTraceNormalReconstruction
open MixedTraceComponentSources GeneratorCoreAmbientBridge
open OrdinaryPLCore RelativeSurfaceGeometry ExteriorGeneratorExhaustion OriginalCofinalCoreCertified
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V : Set stablePlane} (b : V)

def chartBackPath : Path b (chartImageToOriginal V (coordinateAnchor b)) where
  toFun := fun _ => b
  continuous_toFun := continuous_const
  source' := rfl
  target' := Subtype.ext (stableChart.symm_apply_apply b.val).symm

@[simp] theorem chartBackPath_apply (t : unitInterval) : chartBackPath b t = b := rfl

def chartBackMap : FundamentalGroup (stableChart '' V) (coordinateAnchor b) →*
    FundamentalGroup V b :=
  transportedMap (chartImageToOriginal V) (coordinateAnchor b) (chartBackPath b)

theorem chartBackMap_surjective : Function.Surjective (chartBackMap b) := by
  have hi : Function.Surjective (FundamentalGroup.map
      (chartImageToOriginal V) (coordinateAnchor b)) :=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      (stableChart.image V).toHomotopyEquiv (chartImageToOriginal V)
      (fun z => Subtype.ext (stableChart.apply_symm_apply z.val)) (coordinateAnchor b)).2
  exact (fundamentalGroupChangeBasepoint (chartBackPath b)).surjective.comp hi

def originalComponentLoops (T : MultiCoreIn (stableChart '' V)) :
    Set (FundamentalGroup V b) := chartBackMap b '' componentLoops T (coordinateAnchor b)

/-- Each original component generator retains the actual chart inverse,
the actual terminal component inclusion, and the actual mapped connector. -/
theorem original_component_generator_has_literal_map
    (T : MultiCoreIn (stableChart '' V)) {g : FundamentalGroup V b}
    (hg : g ∈ originalComponentLoops b T) :
    ∃ (a : ConnectedComponents T.carrier)
      (x : (connectedComponentComplex T.complex a).space)
      (p : Path (coordinateAnchor b) (componentToAmbient T a x))
      (γ : FundamentalGroup (connectedComponentComplex T.complex a).space x),
      transportedMap ((chartImageToOriginal V).comp (componentToAmbient T a)) x
        ((chartBackPath b).trans (p.map (chartImageToOriginal V).continuous)) γ = g := by
  obtain ⟨h, ⟨a, x, p, γ, rfl⟩, rfl⟩ := hg
  refine ⟨a, x, p, γ, ?_⟩
  change transportedMap ((chartImageToOriginal V).comp (componentToAmbient T a)) x
      ((chartBackPath b).trans (p.map (chartImageToOriginal V).continuous)) γ =
    transportedMap (chartImageToOriginal V) (coordinateAnchor b) (chartBackPath b)
      (fundamentalGroupChangeBasepoint p
        (FundamentalGroup.map (componentToAmbient T a) x γ))
  rw [transportedMap_reanchor, transportedMap_comp]

theorem normalClosure_image_eq_top
    {G H : Type} [Group G] [Group H] (φ : G →* H)
    (hφ : Function.Surjective φ) (S : Set G)
    (hS : Subgroup.normalClosure S = ⊤) :
    Subgroup.normalClosure (φ '' S) = ⊤ := by
  let P : Subgroup H := Subgroup.normalClosure (φ '' S)
  have hpre : Subgroup.normalClosure S ≤ P.comap φ := by
    apply Subgroup.normalClosure_le_normal
    intro g hg
    exact Subgroup.subset_normalClosure ⟨g, hg, rfl⟩
  rw [hS] at hpre
  apply top_unique
  intro h _
  obtain ⟨g, rfl⟩ := hφ h
  exact hpre (show g ∈ (⊤ : Subgroup G) from trivial)

theorem image_loopSet {G H : Type} (φ : G → H) (L : List G) :
    φ '' loopSet L = loopSet (L.map φ) := by
  ext h
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  · intro hh
    obtain ⟨g, hg, heq⟩ := List.mem_map.mp hh
    exact ⟨g, hg, heq⟩

/-- Every actual cofinal core yields the normal reconstruction in the same
original ambient group at the same original b. All abstract generation and
chart-transport obligations are discharged internally. -/
theorem actual_original_cofinal_stage_normal_reconstruction
    (F : SaturatedExhaustion V b) (hV : IsOpen V) (i : ℕ) :
    ∃ (n : ℕ) (T : MultiCoreIn (stableChart '' V))
      (L : List (FundamentalGroup (stableChart '' V) (coordinateAnchor b))),
      ActualMixedTrace (coordinateMultiCore (F.core i)) T n ∧
      SupplementedTrace (coordinateAnchor b) (coordinateMultiCore (F.core i)) T n L ∧
      BiIncompressible (by simp [R3Coordinates]) T ∧
      n + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      (L.map (chartBackMap b)).length ≤ n ∧
      (L.map (chartBackMap b)).length + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      Subgroup.normalClosure
        (originalComponentLoops b T ∪ loopSet (L.map (chartBackMap b))) = ⊤ := by
  obtain ⟨n, T, L, ht, hs, hbi, hc, hl, hlc, hg⟩ :=
    actual_cofinal_stage_normal_reconstruction F hV i
  have hback := normalClosure_image_eq_top (chartBackMap b) (chartBackMap_surjective b)
    (componentLoops T (coordinateAnchor b) ∪ loopSet L) hg
  rw [Set.image_union, image_loopSet] at hback
  exact ⟨n, T, L, ht, hs, hbi, hc, by simpa using hl, by simpa using hlc, hback⟩

end RauzyN4.MixedTraceOriginalSources
