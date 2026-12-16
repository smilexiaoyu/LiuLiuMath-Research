import RauzyN4.RelativeCavityOriginal
import RauzyN4.RelativeCavityPL

/-! Repair each actual original generator neighborhood inside its SAME
closed interlayer. Compactness, PL manifoldness, full-root protection,
sphere filling and original end generation are genuine outputs. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCavityCore
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalRetractiveLayer PolyhedralGeneratorGoal RelativeNeighborhoodGoal
open OriginalNeighborhoodGoal RelativeCavityPL
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
variable (d:Reduction C D i b)(R:Realization d.data){V:Set R3Coordinates}
variable (N:Neighborhood R.carrier d.source.carrier V)
variable (H:Filled d.source.carrier N.complex)

def core:MixedCoreGoal.MultiCoreIn (coordinateCarrier C D i):=
  ⟨H.complex,H.finite_faces,H.manifold,by
    rw [H.space_eq]
    exact (RelativeCavityOriginal.coordinate_inside C D i b d R N).trans d.source_eq.subset⟩

theorem carrier_exact:(core C D i b d R N H).carrier=
    RelativeCavityOriginal.coordinates C D i b d R N:=H.space_eq

theorem old_core_inside:N.complex.space⊆(core C D i b d R N H).carrier:=by
  rw [carrier_exact]
  exact RelativeCavityOriginal.neighborhood_inside C D i b d R N

theorem same_source:(core C D i b d R N H).carrier⊆d.source.carrier:=by
  rw [carrier_exact]
  exact RelativeCavityOriginal.coordinate_inside C D i b d R N

theorem connected:IsConnected (core C D i b d R N H).carrier:=
  H.connected (OriginalManifoldNeighborhood.all_facts C D i b d R N).1.isConnected

theorem cost_le:MixedCoreGoal.cost (core C D i b d R N H)≤
    MixedCoreGoal.cost (OriginalNeighborhoodGoal.core C D i b d R N):=H.complexity_le

theorem root_germ:(core C D i b d R N H).carrier∩d.data.neighborhood=
    d.source.carrier∩d.data.neighborhood:=by
  rw [carrier_exact]
  exact RelativeCavityOriginal.root_germ C D i b d R N

theorem protected_root:RelativeInnerCoreGoal.Protected (rootCoordinates C i)
    (core C D i b d R N H):=
  RelativeBoundaryProtection.protected_of_shrinking_germ d.source
    (core C D i b d R N H) (by simp [R3Coordinates]) (rootCoordinates C i)
    d.source_protected (same_source C D i b d R N H)
    d.data.neighborhood d.data.neighborhood_open d.data.root_inside
    (root_germ C D i b d R N H)

include H in
theorem original_pathConnected:
    IsPathConnected (RelativeCavityOriginal.original C D i b d R N):=by
  have hc:IsConnected H.complex.space:=connected C D i b d R N H
  have hp:IsPathConnected H.complex.space:=
    SimplicialComplex.isPathConnected_geometricSpace H.complex hc
  have he:coordinateChart p '' H.complex.space=RelativeCavityOriginal.original C D i b d R N:=by
    rw [H.space_eq]
    rfl
  rw [←he]
  exact hp.image (coordinateChart_open p).continuous

theorem whole_core_sphere_filling
    (hfill:OriginalLateLayerFillingGoal.LayerSphereFilling C D):
    RetainedChartFillings.ChartSphereFilling p (core C D i b d R N H).carrier:=by
  rw [carrier_exact]
  exact RelativeCavityOriginal.whole_core_sphere_filling C D i b d R N hfill

include H in
theorem all_original_end_basepoints
    (hg:∀x:image C D i b d R N,Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inOriginalEnd C D i b d R N)) x)):
    ∀x:RelativeCavityOriginal.original C D i b d R N,
      Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (RelativeCavityOriginal.inEnd C D i b d R N)) x):=by
  letI:PathConnectedSpace (RelativeCavityOriginal.original C D i b d R N):=
    isPathConnected_iff_pathConnectedSpace.mp (original_pathConnected C D i b d R N H)
  obtain ⟨a,ha⟩:=(OriginalManifoldNeighborhood.original_pathConnected C D i b d R N).nonempty
  let a0:image C D i b d R N:=⟨a,ha⟩
  let a1:RelativeCavityOriginal.original C D i b d R N:=
    Set.inclusion (RelativeCavityOriginal.originalNeighborhoodIn C D i b d R N) a0
  let f:=ContinuousMap.inclusion (RelativeCavityOriginal.inEnd C D i b d R N)
  have hs:Function.Surjective (FundamentalGroup.map f a1):=
    RelativeCavityOriginal.generates_end_at_old_basepoint C D i b d R N hg a0
  intro x
  exact FinitePathCarrierGroups.surjective_at_other_basepoint f (PathConnectedSpace.somePath a1 x) hs

theorem produce:Nonempty (Filled d.source.carrier N.complex):=
  RelativeCavityPL.exists_filled d.source.carrier N.complex (by simp [R3Coordinates])
    (isPolyhedron_space d.source.complex).isCompact N.manifold N.inside

def Facts:Prop:=
  IsConnected (core C D i b d R N H).carrier ∧
  RelativeInnerCoreGoal.Protected (rootCoordinates C i) (core C D i b d R N H) ∧
  MixedCoreGoal.cost (core C D i b d R N H)≤MixedCoreGoal.cost (OriginalNeighborhoodGoal.core C D i b d R N) ∧
  RetainedChartFillings.ChartSphereFilling p (core C D i b d R N H).carrier ∧
  (∀x:RelativeCavityOriginal.original C D i b d R N,Function.Surjective (FundamentalGroup.map
    (ContinuousMap.inclusion (RelativeCavityOriginal.inEnd C D i b d R N)) x))

theorem all_facts
    (hfill:OriginalLateLayerFillingGoal.LayerSphereFilling C D)
    (hg:∀x:image C D i b d R N,Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inOriginalEnd C D i b d R N)) x)):
    Facts C D i b d R N H:=
  ⟨connected C D i b d R N H,protected_root C D i b d R N H,cost_le C D i b d R N H,
    whole_core_sphere_filling C D i b d R N H hfill,all_original_end_basepoints C D i b d R N H hg⟩

end RauzyN4.OriginalCavityCore
