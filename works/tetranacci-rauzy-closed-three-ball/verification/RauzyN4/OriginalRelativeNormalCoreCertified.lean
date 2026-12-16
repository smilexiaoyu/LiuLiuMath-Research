import RauzyN4.ActualSurfaceFinitePresentation
import RauzyN4.FinitelyPresentedNormalCover
import RauzyN4.RelativeFinitelyPresentedOriginalMapLift
import RauzyN4.OriginalLateBoundaryNormalGeneration

/-! A relative finite-presentation source is realized in one actual later
original compact layer.  Its projection is the original end map, and its
entire boundary subgroup is the literal earlier-surface inclusion at that
same stage.  The image is a subgroup of the actual compact-layer group;
this does not assert that the whole layer is a faithful compact core. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalRelativeNormalCoreCertified
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalLayerExhaustion OriginalLayerMaps OriginalEndLayerKernel OriginalEndPi1Goal
open OriginalSurfaceEssentiality ObstructedEssentialEndGoal
open FinitelyPresentedOriginalMapLift RelativeFinitelyPresentedOriginalMapLift
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The same finite-presentation cover and the same later original layer
pay both triangles.  No finite presentation of the end group is assumed. -/
theorem exists_original_relative_lift
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (n : ℕ) (i : Index O) (b : surface (sequence O hO p hp n) i)
    (hnormal : Subgroup.normalClosure
      (Set.range (FundamentalGroup.map (surfaceToBranch _ i) b)) = ⊤) :
    ∃ k : ℕ, ∃ hnk : n < k,
      ∃ d : FinitelyPresentedNormalCover.Cover
        (FundamentalGroup.map (surfaceToBranch (sequence O hO p hp n) i) b),
      ∃ s : d.Carrier →* FundamentalGroup (layer O hO p hp n k i)
        (earlierInclusion (sequence O hO p hp n) (sequence O hO p hp k)
          (strict_nested O hO p hp hnk) i b),
        (FundamentalGroup.map
          (layerToBranch (sequence O hO p hp n) (sequence O hO p hp k) i)
          (earlierInclusion _ _ (strict_nested O hO p hp hnk) i b)).comp s =
            d.projection ∧
        s.comp d.boundary = FundamentalGroup.map
          (earlierInclusion _ _ (strict_nested O hO p hp hnk) i) b := by
  let C := sequence O hO p hp n
  let e := FundamentalGroup.map (surfaceToBranch C i) b
  letI : Group.IsFinitelyPresented (FundamentalGroup (surface C i) b) :=
    ActualSurfaceFinitePresentation.original_surface_fp C i b
  letI : Group.FG (FundamentalGroup (surface C i) b) := by
    obtain ⟨l, f, hf, _⟩ :=
      (inferInstance : Group.IsFinitelyPresented (FundamentalGroup (surface C i) b)).out
    exact Group.fg_iff_exists_freeGroup_hom_surjective_finite.mpr
      ⟨Fin l, inferInstance, f, hf⟩
  letI : Group.FG (FundamentalGroup (closedEndBranch C i) (surfaceToBranch C i b)) :=
    OriginalClosedBranchFG.original_closed_branch_fg C hp i (surfaceToBranch C i b)
  have he : Function.Injective e := selected_original_branch_pi1_injective C hp i b
  obtain ⟨d⟩ := FinitelyPresentedNormalCover.exists_cover e he hnormal
  obtain ⟨k₀, hnk₀, hcap⟩ := OriginalEndLayerGenerators.all_ends_uniform_capture O hO p hp n
  let D := sequence O hO p hp k₀
  let hCD := strict_nested O hO p hp hnk₀
  let b₀ : layer O hO p hp n k₀ i := earlierInclusion C D hCD i b
  let a := FundamentalGroup.map (earlierInclusion C D hCD i) b
  have ht : d.projection.comp d.boundary =
      (branchMap O hO p hp n k₀ i b₀).comp a := by
    refine d.triangle.trans ?_
    apply MonoidHom.ext
    intro z
    induction z using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  obtain ⟨k, hk₀k, s, hs, hsb⟩ := original_relative_map_lifts
    O hO p hp n k₀ i b₀ (hcap k₀ le_rfl i) a d.boundary d.projection ht
  let hnk : n < k := lt_of_lt_of_le hnk₀ hk₀k
  refine ⟨k, hnk, d, s, hs, ?_⟩
  refine hsb.trans ?_
  apply MonoidHom.ext
  intro z
  induction z using Path.Homotopic.Quotient.ind with
  | mk q => rfl

/-- Original quantifiers: the threshold is chosen before every later
original stage, original end label and actual surface basepoint.  The
realizing layer may depend on these parameters. -/
theorem all_original_relative_lifts
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m : ℕ) :
    ∃ N : ℕ, m < N ∧ ∀ n : ℕ, N ≤ n → ∀ i : Index O,
      ∀ b : surface (sequence O hO p hp n) i,
      ∃ k : ℕ, ∃ hnk : n < k,
      ∃ d : FinitelyPresentedNormalCover.Cover
        (FundamentalGroup.map (surfaceToBranch (sequence O hO p hp n) i) b),
      ∃ s : d.Carrier →* FundamentalGroup (layer O hO p hp n k i)
        (earlierInclusion (sequence O hO p hp n) (sequence O hO p hp k)
          (strict_nested O hO p hp hnk) i b),
        (FundamentalGroup.map
          (layerToBranch (sequence O hO p hp n) (sequence O hO p hp k) i)
          (earlierInclusion _ _ (strict_nested O hO p hp hnk) i b)).comp s =
            d.projection ∧
        s.comp d.boundary = FundamentalGroup.map
          (earlierInclusion _ _ (strict_nested O hO p hp hnk) i) b := by
  obtain ⟨N, hmN, hN⟩ := OriginalLateBoundaryNormalGeneration.all_ends_uniform_after O hO p hp m
  exact ⟨N, hmN, fun n hNn i b =>
    exists_original_relative_lift O hO p hp n i b (hN n hNn i b)⟩

end RauzyN4.OriginalRelativeNormalCoreCertified
