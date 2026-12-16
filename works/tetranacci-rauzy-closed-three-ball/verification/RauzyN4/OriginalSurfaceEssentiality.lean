import RauzyN4.FrozenObstructedEssentialEndGoal

/-! Convert a trivial group at ONE actual basepoint to simple connectivity
of the same compact PL surface, then use the accepted PL sphere recognition.
No replacement of the original surface, no assumed genus classification. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalSurfaceEssentiality
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces ObstructedEssentialEndGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem simplyConnected_of_one_trivial_group {X:Type*}[TopologicalSpace X]
    [PathConnectedSpace X](b:X)[Subsingleton (FundamentalGroup X b)]:SimplyConnectedSpace X:=by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance,?_⟩
  intro x a
  let e:=FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x b
  letI:Subsingleton (FundamentalGroup X x):=e.toEquiv.subsingleton
  have he:(Path.Homotopic.Quotient.mk a:FundamentalGroup X x)=
      (Path.Homotopic.Quotient.mk (Path.refl x):FundamentalGroup X x):=
    @Subsingleton.elim (FundamentalGroup X x) inferInstance _ _
  exact Path.Homotopic.Quotient.eq.mp he

variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

instance surfaceFacesFinite (C:EndSurfaceCore O hO p)(i:Index O):Finite (surfaceComplex C i).faces:=
  (connectedComponentComplex_faces_finite (boundaryComplex 3 C.complex) (surfaceIndex C i)).to_subtype

theorem surface_manifold (C:EndSurfaceCore O hO p)(i:Index O):
    IsCombinatorialManifold 2 (surfaceComplex C i):=
  (isCombinatorialManifold_boundaryComplex C.complex C.manifold).connectedComponentComplex _

theorem surface_connected (C:EndSurfaceCore O hO p)(i:Index O):
    IsConnected (surfaceComplex C i).space:=
  isConnected_connectedComponentComplex_space (boundaryComplex 3 C.complex) _

def surfaceHomeomorph (C:EndSurfaceCore O hO p)(i:Index O):
    (surfaceComplex C i).space≃ₜsurface C i:=
  (coordinateChart_open p).isEmbedding.homeomorphImage _

theorem sphere_of_original_group_trivial (C:EndSurfaceCore O hO p)(i:Index O)
    (b:surface C i)[Subsingleton (FundamentalGroup (surface C i) b)]:
    IsPLSphere 2 (surfaceComplex C i).space:=by
  let L:=surfaceComplex C i
  letI:LocallyPathConnectedSpace L.space:=InteriorHandlePi1.locallyPathConnectedSpace_finite_complex L
  letI:ConnectedSpace L.space:=isConnected_iff_connectedSpace.mp (surface_connected C i)
  letI:PathConnectedSpace L.space:=PathConnectedSpace.of_locallyPathConnectedSpace
  let e:=surfaceHomeomorph C i
  let x:=e.symm b
  let g:=fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv x b (e.apply_symm_apply b)
  letI:Subsingleton (FundamentalGroup L.space x):=g.toEquiv.subsingleton
  letI:SimplyConnectedSpace L.space:=simplyConnected_of_one_trivial_group x
  exact (surface_manifold C i).isPLSphere_two_of_simplyConnectedSpace L

theorem original_surface_group_nontrivial (C:EndSurfaceCore O hO p)(i:Index O)
    (h:¬IsPLSphere 2 (surfaceComplex C i).space)(b:surface C i):
    Nontrivial (FundamentalGroup (surface C i) b):=by
  rcases subsingleton_or_nontrivial (FundamentalGroup (surface C i) b) with ht|hn
  · letI:=ht
    exact (h (sphere_of_original_group_trivial C i b)).elim
  · exact hn

theorem original_end_group_nontrivial (C:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O)
    (h:¬IsPLSphere 2 (surfaceComplex C i).space)(b:surface C i):
    Nontrivial (FundamentalGroup (closedEndBranch C i) (surfaceToBranch C i b)):=by
  letI:=original_surface_group_nontrivial C i h b
  exact (selected_original_branch_pi1_injective C hp i b).nontrivial

theorem actual_surface_euler_lt_two (C:EndSurfaceCore O hO p)(i:Index O)
    (h:¬IsPLSphere 2 (surfaceComplex C i).space):
    SimplicialComplex.faceEulerChar (surfaceComplex C i).toPreAbstractSimplicialComplex < 2:=by
  have hle:=(surface_manifold C i).faceEulerChar_le_two (surfaceComplex C i) (surface_connected C i)
  apply lt_of_le_of_ne hle
  intro he
  exact h ((surface_manifold C i).isPLSphere_two_of_faceEulerChar_eq_two
    (surfaceComplex C i) (surface_connected C i) he)

end RauzyN4.OriginalSurfaceEssentiality
