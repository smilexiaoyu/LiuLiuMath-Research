import RauzyN4.FrozenPositiveGenusEndGoal
import RauzyN4.ObstructedEssentialEndsCertified

/-! Positive genus is produced on the EXACT selected finite PL complex.
Ambient three-space supplies orientation and Euler parity; nonsphericity
then gives Euler <= 0, first Betti >= 2, and handle count >= 1. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalPositiveGenusEnds
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents GeometricEngulfingGoal
open ObstructedEssentialEndGoal PositiveGenusEndGoal OriginalSurfaceEssentiality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem nonspherical_original_surface_positive_genus (C:EndSurfaceCore O hO p)(i:Index O)
    (hn:¬IsPLSphere 2 (surfaceComplex C i).space):
    IsOrientable 2 (surfaceComplex C i) ∧
      SimplicialComplex.faceEulerChar (surfaceComplex C i).toPreAbstractSimplicialComplex ≤ 0 ∧
      2 ≤ DifferentialGeometry.Homology.bettiOne (surfaceComplex C i).space:=by
  let L:=surfaceComplex C i
  have hm:=surface_manifold C i
  have hc:=surface_connected C i
  have hd:Module.finrank ℝ R3Coordinates=3:=by simp [R3Coordinates]
  have ho:=hm.isOrientable_of_finrank_eq_three L hd hc
  have ht:=actual_surface_euler_lt_two C i hn
  have hev:=hm.even_eulerChar_of_finrank_eq_three L hd hc
  have hformula:=hm.eulerChar_eq_two_sub_bettiOne_of_isOrientable L hc ho
  have he:eulerChar L ≤ 0:=by
    obtain ⟨k,hk⟩:=hev
    change eulerChar L < 2 at ht
    omega
  refine ⟨ho,he,?_⟩
  change 2 ≤ DifferentialGeometry.Homology.bettiOne L.space
  omega

theorem essential_core_positive_genus (C:EndSurfaceCore O hO p)(h:EssentialEndCore C):
    PositiveGenusCore C:=fun i=>nonspherical_original_surface_positive_genus C i (h i).1

theorem original_frozen_positive_genus:FrozenObstructedPositiveGenusEnds:=by
  intro O hO p hp hSF hno
  obtain ⟨N,hN⟩:=ObstructedEssentialEndsCertified.original_frozen_essential_ends O hO p hp hSF hno
  exact ⟨N,fun n hn=>essential_core_positive_genus _ (hN n hn)⟩

theorem actual_genus_at_least_one (C:EndSurfaceCore O hO p)(h:PositiveGenusCore C)(i:Index O):
    1 ≤ DifferentialGeometry.Homology.bettiOne (surfaceComplex C i).space / 2:=by
  have hb:=(h i).2.2
  omega

end RauzyN4.OriginalPositiveGenusEnds
