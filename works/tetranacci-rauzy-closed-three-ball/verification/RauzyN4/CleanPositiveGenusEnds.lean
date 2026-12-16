import RauzyN4.OriginalPositiveGenusEnds
import RauzyN4.SphericalEndCleanCoreIdentity

/-! The SAME cleaned original cores inherit persistent geometric
obstruction, hence positive-genus selected boundary at every late stage.
Multiple original complement labels provide this obstruction at stage zero. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.CleanPositiveGenusEnds
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents OriginalFiniteTails
open OriginalCleanEndExhaustion GeometricEngulfingGoal
open ObstructedEssentialEndGoal PositiveGenusEndGoal ObstructedEssentialEndsCertified
open OriginalPositiveGenusEnds SphericalEndCleanCoreIdentity
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem clean_unengulfable (C:EndSurfaceCore O hO p)(hp:p∉O)
    (hno:OriginalGeometricConfinement.Unengulfable O p C.carrier):
    OriginalGeometricConfinement.Unengulfable O p (clean C hp).carrier:=by
  intro B hBc hB hBO hCB
  apply hno B hBc hB hBO
  have hC:C.carrier⊆(clean C hp).carrier:=by
    rw [clean_carrier]
    exact OriginalCleanCoreGeometry.core_in_filled C
  exact hC.trans hCB

theorem same_clean_core_essential_positive_genus (C:EndSurfaceCore O hO p)(hp:p∉O)
    (hSF:ChartwiseSphereFilling O)(hno:OriginalGeometricConfinement.Unengulfable O p C.carrier):
    EssentialEndCore (clean C hp) ∧ PositiveGenusCore (clean C hp):=by
  have he:=essential_core_of_unengulfable (clean C hp) hp hSF (clean_unengulfable C hp hno)
  exact ⟨he,essential_core_positive_genus _ he⟩

theorem actual_multiended_cores_positive (C:EndSurfaceCore O hO p)(hp:p∉O)
    (hSF:ChartwiseSphereFilling O)[Nontrivial (Index O)]:
    EssentialEndCore C ∧ PositiveGenusCore C:=by
  have he:=essential_core_of_unengulfable C hp hSF (multiple_ends_core_unengulfable C)
  exact ⟨he,essential_core_positive_genus C he⟩

theorem actual_all_late_raw_and_clean (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(hSF:ChartwiseSphereFilling O)(hno:¬BallEngulfing O p):
    ∃N:ℕ,PersistentBallObstruction O hO p hp N ∧
      ∀n:ℕ,N ≤ n →
        (EssentialEndCore (sequence O hO p hp n) ∧ PositiveGenusCore (sequence O hO p hp n)) ∧
        (EssentialEndCore (cleanSequence O hO p hp n) ∧ PositiveGenusCore (cleanSequence O hO p hp n)):=by
  obtain ⟨N,hN,_⟩:=OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  refine ⟨N,hN,?_⟩
  intro n hn
  have he:=essential_core_of_unengulfable _ hp hSF (hN n hn)
  exact ⟨⟨he,essential_core_positive_genus _ he⟩,same_clean_core_essential_positive_genus _ hp hSF (hN n hn)⟩

end RauzyN4.CleanPositiveGenusEnds
