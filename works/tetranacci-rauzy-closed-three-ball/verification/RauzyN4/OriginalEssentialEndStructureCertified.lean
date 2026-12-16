import RauzyN4.CleanPositiveGenusEnds
import RauzyN4.OriginalEssentialEndAllBasepoints

/-! Canonical original remaining-branch structure: all sufficiently late
selected surfaces are orientable positive-genus surfaces, their genuine
closed ends have nontrivial finitely generated groups at EVERY basepoint,
and actual finite interlayers retain the earlier surface monomorphism. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEssentialEndStructureCertified
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalCleanEndExhaustion OriginalLayerMaps OriginalLayerExhaustion
open GeometricEngulfingGoal ObstructedEssentialEndGoal PositiveGenusEndGoal
open OriginalSurfaceEssentiality ObstructedEssentialEndsCertified OriginalPositiveGenusEnds
open OriginalEssentialEndAllBasepoints CleanPositiveGenusEnds
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_essential_structure:FrozenObstructedEssentialEnds:=
  original_frozen_essential_ends

theorem original_frozen_positive_genus_structure:FrozenObstructedPositiveGenusEnds:=
  original_frozen_positive_genus

theorem original_frozen_cofinal_sphere_completion:FrozenCofinalSphericalEndsComplete:=
  original_frozen_cofinal_spherical_completion

theorem original_all_basepoint_nontrivial_fg_ends (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(hSF:ChartwiseSphereFilling O)(hno:¬BallEngulfing O p):
    ∃N:ℕ,∀n:ℕ,N ≤ n →
      PositiveGenusCore (sequence O hO p hp n) ∧
      ∀i:Index O,IsPathConnected (closedEndBranch (sequence O hO p hp n) i) ∧
        ∀x:closedEndBranch (sequence O hO p hp n) i,
          Nontrivial (FundamentalGroup (closedEndBranch (sequence O hO p hp n) i) x) ∧
          Group.FG (FundamentalGroup (closedEndBranch (sequence O hO p hp n) i) x):=by
  obtain ⟨N,hN⟩:=original_frozen_essential_ends O hO p hp hSF hno
  refine ⟨N,?_⟩
  intro n hn
  refine ⟨essential_core_positive_genus _ (hN n hn),?_⟩
  intro i
  exact ⟨original_sequence_branch_pathConnected O hO p hp n i,fun x=>
    ⟨all_original_end_basepoints_nontrivial O hO p hp n i (hN n hn) x,
      OriginalClosedBranchFG.original_closed_branch_fg _ hp i x⟩⟩

/-- The earlier original boundary monomorphism was already established.
The new positive-genus source now forces the actual finite layer group
to be nontrivial. No injectivity of the later boundary is asserted. -/
theorem original_layer_has_actual_essential_surface (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(m n:ℕ)(hmn:m<n)(i:Index O)
    (h:EssentialEndCore (sequence O hO p hp m))(b:surface (sequence O hO p hp m) i):
    Function.Injective (FundamentalGroup.map
      (earlierInclusion _ _ (strict_nested O hO p hp hmn) i) b) ∧
    Nontrivial (FundamentalGroup (OriginalLayerExhaustion.layer O hO p hp m n i)
      (earlierInclusion _ _ (strict_nested O hO p hp hmn) i b)):=by
  have hinj:=earlier_inclusion_pi1_injective _ _ hp (strict_nested O hO p hp hmn) i b
  letI:Nontrivial (FundamentalGroup (surface (sequence O hO p hp m) i) b):=(h i).2.1 b
  exact ⟨hinj,hinj.nontrivial⟩

end RauzyN4.OriginalEssentialEndStructureCertified
