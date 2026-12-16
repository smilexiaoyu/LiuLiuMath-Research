import RauzyN4.CollaredBoundaryNormalGeneration
import RauzyN4.OriginalCapturedCrossStage

/-! The literal ORIGINAL late surface normally generates its own closed
end once the original compact layer has captured the earlier end group.
All collar, side-density and path-connectivity premises are supplied by
the original sequence.  The final threshold is uniform in the end label,
basepoint and all later stages.  No inner-boundary faithfulness premise is
used or concluded. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.OriginalLateBoundaryNormalGeneration
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces OriginalCompactLayer
open OriginalLayerMaps OriginalLayerExhaustion CrossStageGoal OriginalCrossStageCover
open OriginalCrossStageCollar OriginalSurfaceEssentiality ObstructedEssentialEndGoal
open OriginalEndPi1Goal TerminalCollarPrimitives OriginalCapturedCrossStage
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : DecidableEq R3Coordinates := Classical.decEq _

theorem captured_later_boundary_hom_eq_one
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m n : ℕ) (hmn : m < n) (i : Index O)
    (hcap : LayerCapture (sequence O hO p hp m) (sequence O hO p hp n) i)
    (b : surface (sequence O hO p hp n) i)
    {G : Type} [Group G]
    (φ : FundamentalGroup (closedEndBranch (sequence O hO p hp n) i)
      (surfaceToBranch _ i b) →* G)
    (hφ : φ.comp (FundamentalGroup.map (surfaceToBranch _ i) b) = 1) :
    φ = 1 := by
  let C := sequence O hO p hp m
  let D := sequence O hO p hp n
  let hCD := strict_nested O hO p hp hmn
  letI : PathConnectedSpace (surface D i) := isPathConnected_iff_pathConnectedSpace.mp
    (original_surface_pathConnected D i)
  obtain ⟨c⟩ := exists_original_late_surface_collar C D hCD i
  let P := leftSide C D i
  let Q := rightSide C D i
  let rP : C(P, carrier C D i) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let rQ : C(Q, closedEndBranch D i) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let jP : C(carrier C D i, P) :=
    ⟨fun y => ⟨⟨y.val, carrier_in_earlier_branch C D i y.property⟩, y.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let jQ : C(closedEndBranch D i, Q) :=
    ⟨fun y => ⟨⟨y.val, laterBranchSubset C D hCD i y.property⟩, y.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hpc : IsPathConnected P :=
    (OriginalEndLayerGenerators.layer_pathConnected O hO p hp m n hmn i).preimage_coe
      (carrier_in_earlier_branch C D i)
  have hqc : IsPathConnected Q :=
    (OriginalEssentialEndAllBasepoints.original_sequence_branch_pathConnected O hO p hp n i).preimage_coe
      (laterBranchSubset C D hCD i)
  have hs : ∀ x : P, Function.Surjective (FundamentalGroup.map (subsetToAmbient P) x) := by
    intro x g
    obtain ⟨w, hw⟩ := hcap (rP x) g
    refine ⟨FundamentalGroup.map jP (rP x) w, ?_⟩
    have ht : FundamentalGroup.map (subsetToAmbient P) (jP (rP x))
        (FundamentalGroup.map jP (rP x) w) =
          FundamentalGroup.map (layerToBranch C D i) (rP x) w := by
      induction w using Path.Homotopic.Quotient.ind with
      | mk a => rfl
    exact ht.trans hw
  let f := domainBoundaryInclusion c ((overlap C D hCD i).symm.subset.trans inter_subset_right)
  let ψ := φ.comp (FundamentalGroup.map rQ (f b))
  have hkill : ψ.comp (FundamentalGroup.map f b) = 1 := by
    apply MonoidHom.ext
    intro a
    change φ (FundamentalGroup.map rQ (f b) (FundamentalGroup.map f b a)) = 1
    have ht : FundamentalGroup.map rQ (f b) (FundamentalGroup.map f b a) =
        FundamentalGroup.map (surfaceToBranch D i) b a := by
      induction a using Path.Homotopic.Quotient.ind with
      | mk q => rfl
    rw [ht]
    exact DFunLike.congr_fun hφ a
  have hψ : ψ = 1 :=
    CollaredBoundaryNormalGeneration.right_hom_eq_one_of_left_captures c
      (cover C D hCD i) (overlap C D hCD i)
      (left_difference_dense C D hCD i) (right_difference_dense C D hCD i)
      hpc hqc hs b ψ hkill
  have hrQ : Function.Surjective (FundamentalGroup.map rQ (f b)) :=
    CapturedCollarHelpers.retraction_map_surjective jQ rQ (fun _ => rfl)
      (surfaceToBranch D i b)
  apply MonoidHom.ext
  intro q
  obtain ⟨w, rfl⟩ := hrQ q
  exact DFunLike.congr_fun hψ w

theorem captured_later_boundary_normally_generates
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m n : ℕ) (hmn : m < n) (i : Index O)
    (hcap : LayerCapture (sequence O hO p hp m) (sequence O hO p hp n) i)
    (b : surface (sequence O hO p hp n) i) :
    Subgroup.normalClosure
      (Set.range (FundamentalGroup.map (surfaceToBranch _ i) b)) = ⊤ := by
  let f := FundamentalGroup.map (surfaceToBranch (sequence O hO p hp n) i) b
  let N := Subgroup.normalClosure (Set.range f)
  let q := QuotientGroup.mk' N
  have hqf : q.comp f = 1 := by
    apply MonoidHom.ext
    intro a
    exact (QuotientGroup.eq_one_iff (f a)).2 (Subgroup.subset_normalClosure ⟨a, rfl⟩)
  have hq : q = 1 :=
    captured_later_boundary_hom_eq_one O hO p hp m n hmn i hcap b q hqf
  apply le_antisymm le_top
  intro a _
  apply (QuotientGroup.eq_one_iff a).1
  change q a = 1
  rw [hq]
  rfl

/-- The original threshold is chosen before every late stage, end label
and boundary basepoint.  It uses only the original ControlledDomain data. -/
theorem all_ends_uniform_after
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m : ℕ) :
    ∃ N : ℕ, m < N ∧ ∀ n : ℕ, N ≤ n → ∀ i : Index O,
      ∀ b : surface (sequence O hO p hp n) i,
        Subgroup.normalClosure
          (Set.range (FundamentalGroup.map (surfaceToBranch _ i) b)) = ⊤ := by
  obtain ⟨N, hmN, hN⟩ := OriginalEndLayerGenerators.all_ends_uniform_capture O hO p hp m
  exact ⟨N, hmN, fun n hNn i b =>
    captured_later_boundary_normally_generates O hO p hp m n (lt_of_lt_of_le hmN hNn)
      i (hN n hNn i) b⟩

end RauzyN4.OriginalLateBoundaryNormalGeneration
