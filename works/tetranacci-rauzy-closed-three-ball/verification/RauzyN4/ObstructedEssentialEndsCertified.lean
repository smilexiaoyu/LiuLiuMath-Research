import RauzyN4.OriginalEndSphereEngulfing
import RauzyN4.OriginalSurfaceEssentiality

/-! One fixed actual compact obstruction excludes EVERY original end
sphere after one common stage. Cofinal occurrences of a spherical end
(including varying labels) instead pay actual ball engulfing and completion. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.ObstructedEssentialEndsCertified
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents GeometricEngulfingGoal
open ObstructedEssentialEndGoal OriginalEndSphereEngulfing OriginalSurfaceEssentiality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem essential_core_of_unengulfable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (C:EndSurfaceCore O hO p)(hp:p∉O)(hSF:ChartwiseSphereFilling O)
    (hno:OriginalGeometricConfinement.Unengulfable O p C.carrier):EssentialEndCore C:=by
  intro i
  have hn:¬IsPLSphere 2 (surfaceComplex C i).space:=by
    intro hs
    obtain ⟨B,hBc,hB,hBO,_,_,hCB⟩:=selected_sphere_engulfs_original_core C hp hSF i hs
    exact hno B hBc hB hBO hCB
  exact ⟨hn,original_surface_group_nontrivial C i hn,original_end_group_nontrivial C hp i hn⟩

theorem original_frozen_essential_ends:FrozenObstructedEssentialEnds:=by
  intro O hO p hp hSF hno
  obtain ⟨N,hN,_⟩:=OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  exact ⟨N,fun n hn=>essential_core_of_unengulfable _ hp hSF (hN n hn)⟩

theorem cofinal_spherical_ends_engulf (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(hSF:ChartwiseSphereFilling O)
    (hs:∀N:ℕ,∃n:ℕ,N ≤ n ∧ ∃i:Index O,IsPLSphere 2 (surfaceComplex (sequence O hO p hp n) i).space):
    BallEngulfing O p:=by
  intro K hK hKO
  obtain ⟨N,hN⟩:=sequence_compact_cofinal O hO p hp K hK hKO
  obtain ⟨n,hn,i,hi⟩:=hs N
  obtain ⟨B,hBc,hB,hBO,_,_,hCB⟩:=selected_sphere_engulfs_original_core _ hp hSF i hi
  exact ⟨B,hBc,hB,((hN.trans interior_subset).trans (sequence_mono O hO p hp hn)).trans hCB,hBO⟩

theorem original_frozen_cofinal_spherical_completion:FrozenCofinalSphericalEndsComplete:=by
  intro O hO p hp hSF hs
  exact OriginalBallUnionCertified.original_frozen_boundary_completion O hO p hp
    (OriginalEngulfingExhaustion.exhaustion O hO p hp (cofinal_spherical_ends_engulf O hO p hp hSF hs))

/-- A single basepoint in a cofinal selection of original closed ends suffices;
the chosen end label may vary. The original boundary inclusion is consumed. -/
theorem cofinal_trivial_original_ends_complete (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(hSF:ChartwiseSphereFilling O)
    (hs:∀N:ℕ,∃n:ℕ,N ≤ n ∧ ∃i:Index O,∃b:surface (sequence O hO p hp n) i,
      Subsingleton (FundamentalGroup (OriginalIncompressibleEndSurfaces.closedEndBranch
        (sequence O hO p hp n) i) (OriginalIncompressibleEndSurfaces.surfaceToBranch _ i b))):
    CompletionBoundaryCharts.HasBoundaryCompletion O:=by
  apply original_frozen_cofinal_spherical_completion O hO p hp hSF
  intro N
  obtain ⟨n,hn,i,b,hb⟩:=hs N
  let C:=sequence O hO p hp n
  letI:=hb
  have hi:=OriginalIncompressibleEndSurfaces.selected_original_branch_pi1_injective C hp i b
  letI:Subsingleton (FundamentalGroup (surface C i) b):=⟨fun x y=>hi (Subsingleton.elim _ _)⟩
  exact ⟨n,hn,i,sphere_of_original_group_trivial C i b⟩

end RauzyN4.ObstructedEssentialEndsCertified
