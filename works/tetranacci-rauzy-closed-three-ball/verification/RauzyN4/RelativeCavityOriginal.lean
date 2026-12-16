import RauzyN4.RelativeCavityHull
import RauzyN4.OriginalRelativeNeighborhoodConsumer

/-! Original-object consequences of relative filling. There is no
claim that the enlargement is a deformation retraction or preserves pi1.
Original target generation instead follows from the literal factorization. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeCavityOriginal
open SphericalCoreDomains R148ActualSphereCompactification OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents OriginalLayerPolyhedron
open OriginalRelativeLayerSource OriginalRetractiveLayer PolyhedralGeneratorGoal
open RelativeNeighborhoodGoal OriginalNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
variable (d:Reduction C D i b)(R:Realization d.data){V:Set R3Coordinates}
variable (N:Neighborhood R.carrier d.source.carrier V)

def coordinates:Set R3Coordinates:=RelativeCavityHull.filled d.source.carrier N.complex.space
def original:Set SphereThree:=coordinateChart p '' coordinates C D i b d R N

theorem coordinate_inside:coordinates C D i b d R N⊆d.source.carrier:=
  RelativeCavityHull.inside _ _ N.inside

theorem neighborhood_inside:N.complex.space⊆coordinates C D i b d R N:=
  RelativeCavityHull.original_subset _ _

theorem coordinate_compact:IsCompact (coordinates C D i b d R N):=
  RelativeCavityHull.compact _ _ (isPolyhedron_space d.source.complex).isCompact
    (isPolyhedron_space N.complex).isClosed N.inside

theorem coordinate_connected:IsConnected (coordinates C D i b d R N):=
  RelativeCavityHull.connected _ _ (isPolyhedron_space N.complex).isClosed
    (OriginalManifoldNeighborhood.all_facts C D i b d R N).1.isConnected

theorem original_compact:IsCompact (original C D i b d R N):=
  (coordinate_compact C D i b d R N).image (coordinateChart_open p).continuous

theorem original_connected:IsConnected (original C D i b d R N):=
  (coordinate_connected C D i b d R N).image _ (coordinateChart_open p).continuous.continuousOn

theorem root_germ:coordinates C D i b d R N∩d.data.neighborhood=
    d.source.carrier∩d.data.neighborhood:=
  RelativeCavityHull.same_original_germ _ _ N.inside _
    (OriginalManifoldNeighborhood.root_germ C D i b d R N)

theorem original_root_germ:∃U:Set SphereThree,IsOpen U ∧ surface C i⊆U ∧
    original C D i b d R N∩U=OriginalCompactLayer.carrier C D i∩U:=by
  refine ⟨coordinateChart p '' d.data.neighborhood,
    (coordinateChart_open p).isOpenMap _ d.data.neighborhood_open,image_mono d.data.root_inside,?_⟩
  change (coordinateChart p '' coordinates C D i b d R N)∩_=_
  rw [←Set.image_inter (coordinateChart_open p).injective,root_germ C D i b d R N,
    Set.image_inter (coordinateChart_open p).injective,d.source_image]

theorem same_original_filling_retained:
    BoundaryDeletionRetention.Retains (OriginalCompactLayer.carrier C D i)
      (original C D i b d R N):=by
  have h:=RetainedChartFillings.retains_image (coordinateChart p) (coordinateChart_open p)
    (RelativeCavityHull.retains_original_fillings _ _ N.inside)
  rwa [d.source_image] at h

theorem whole_core_sphere_filling
    (hfill:OriginalLateLayerFillingGoal.LayerSphereFilling C D):
    RetainedChartFillings.ChartSphereFilling p (coordinates C D i b d R N):=by
  apply RetainedChartFillings.chart_filling_of_retained p
    (RelativeCavityHull.retains_original_fillings _ _ N.inside)
  intro S hS hSin
  rw [d.source_image] at hSin
  obtain ⟨B,hBc,hBS,hB,hBi⟩:=hfill i S hS hSin
  exact ⟨B,hBc,hBS,hB,by rwa [d.source_image]⟩

def inLayer:original C D i b d R N⊆OriginalCompactLayer.carrier C D i:=
  (image_mono (coordinate_inside C D i b d R N)).trans d.source_image.subset

def inEnd:original C D i b d R N⊆OriginalIncompressibleEndSurfaces.closedEndBranch C i:=
  (inLayer C D i b d R N).trans (OriginalCompactLayer.carrier_in_earlier_branch C D i)

def originalNeighborhoodIn:image C D i b d R N⊆original C D i b d R N:=
  image_mono (neighborhood_inside C D i b d R N)

theorem old_piece_retraction (a:ConnectedComponents d.data.terminal.carrier):
    ∃hsub:piece C D i b d a⊆original C D i b d R N,
      ∃r:C(original C D i b d R N,piece C D i b d a),Function.LeftInverse r (Set.inclusion hsub):=by
  obtain ⟨hN,rN,_⟩:=OriginalManifoldNeighborhood.old_piece_retracts C D i b d R N a
  let hs:=hN.trans (originalNeighborhoodIn C D i b d R N)
  obtain ⟨r,hr⟩:=original_layer_piece_retraction C D i b d a
  exact ⟨hs,r.comp (ContinuousMap.inclusion (inLayer C D i b d R N)),fun x=>hr x⟩

/-- This is a factorization through the actual enlargement, not an
assertion that the enlargement inclusion itself is surjective. -/
theorem generates_end_at_old_basepoint
    (hg:∀x:image C D i b d R N,Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inOriginalEnd C D i b d R N)) x))
    (x:image C D i b d R N):
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (inEnd C D i b d R N))
      (Set.inclusion (originalNeighborhoodIn C D i b d R N) x)):=by
  let j:=ContinuousMap.inclusion (originalNeighborhoodIn C D i b d R N)
  let f:=ContinuousMap.inclusion (inEnd C D i b d R N)
  intro g
  obtain ⟨u,hu⟩:=hg x g
  refine ⟨FundamentalGroup.map j x u,?_⟩
  have ht:=LiteralDeformationMaps.original_kernel_triangle j f x
  exact (congrArg (fun h=>h u) ht).trans hu

end RauzyN4.RelativeCavityOriginal
