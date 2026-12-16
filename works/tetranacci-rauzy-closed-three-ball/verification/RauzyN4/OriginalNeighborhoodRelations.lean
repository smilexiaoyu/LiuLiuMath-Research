import RauzyN4.OriginalManifoldNeighborhood
import RauzyN4.ExactSourceKernel

/-! Kernel transport into the SAME original closed end. Thickening changes
neither the relation kernel nor the question of original-end faithfulness.
The statement remains meaningful when the original kernel is nontrivial. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalNeighborhoodRelations
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRetractiveLayer
open PolyhedralGeneratorGoal RelativeNeighborhoodGoal OriginalNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
variable (d:Reduction C D i b)(R:Realization d.data){V:Set R3Coordinates}
variable (N:Neighborhood R.carrier d.source.carrier V)

theorem original_core_inclusion_bijective (x:OriginalPolyhedralGeneratorGoal.network C D i b d R):
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion (coreInImage C D i b d R N)) x):=
  LiteralDeformationMaps.original_inclusion_bijective (coreInImage C D i b d R N)
    (OriginalManifoldNeighborhood.original_deformation C D i b d R N) x

theorem original_end_kernel_image (x:OriginalPolyhedralGeneratorGoal.network C D i b d R):
    ((FundamentalGroup.map (ContinuousMap.inclusion ((coreInImage C D i b d R N).trans
      (inOriginalEnd C D i b d R N))) x).ker).map
      (FundamentalGroup.map (ContinuousMap.inclusion (coreInImage C D i b d R N)) x)=
    (FundamentalGroup.map (ContinuousMap.inclusion (inOriginalEnd C D i b d R N))
      (Set.inclusion (coreInImage C D i b d R N) x)).ker:=by
  let j:=ContinuousMap.inclusion (coreInImage C D i b d R N)
  let f:=ContinuousMap.inclusion (inOriginalEnd C D i b d R N)
  have ht:=LiteralDeformationMaps.original_kernel_triangle j f x
  have he:=ExactSourceKernel.image_kernel_eq (FundamentalGroup.map j x) (FundamentalGroup.map f (j x))
    (original_core_inclusion_bijective C D i b d R N x).2
  rw [ht] at he
  exact he

theorem original_end_injection_iff (x:OriginalPolyhedralGeneratorGoal.network C D i b d R):
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion (inOriginalEnd C D i b d R N))
      (Set.inclusion (coreInImage C D i b d R N) x)) ↔
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion ((coreInImage C D i b d R N).trans
      (inOriginalEnd C D i b d R N))) x):=
  LiteralDeformationMaps.injectivity_equivalent (ContinuousMap.inclusion (coreInImage C D i b d R N))
    (ContinuousMap.inclusion (inOriginalEnd C D i b d R N)) x
    (original_core_inclusion_bijective C D i b d R N x)

theorem all_original_end_generators
    (hg:OriginalPolyhedralGeneratorGoal.EndGeneration C D i b d R):
    ∀x:image C D i b d R N,Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inOriginalEnd C D i b d R N)) x):=by
  have hconn: IsPathConnected (OriginalPolyhedralGeneratorGoal.network C D i b d R):=
    (PolyhedralRetainedGenerator.pathConnected d.data R).image (coordinateChart_open p).continuous
  obtain ⟨p0,hp0⟩:=hconn.nonempty
  let x0:OriginalPolyhedralGeneratorGoal.network C D i b d R:=⟨p0,hp0⟩
  let j:=ContinuousMap.inclusion (coreInImage C D i b d R N)
  let f:=ContinuousMap.inclusion (inOriginalEnd C D i b d R N)
  have hbase:Function.Surjective (FundamentalGroup.map f (j x0)):=by
    intro g
    obtain ⟨u,hu⟩:=hg x0 g
    exact ⟨FundamentalGroup.map j x0 u,
      (congrArg (fun f=>f u) (LiteralDeformationMaps.original_kernel_triangle j f x0)).trans hu⟩
  letI:PathConnectedSpace (image C D i b d R N):=isPathConnected_iff_pathConnectedSpace.mp
    (OriginalManifoldNeighborhood.original_pathConnected C D i b d R N)
  intro x
  exact FinitePathCarrierGroups.surjective_at_other_basepoint f (PathConnectedSpace.somePath (j x0) x) hbase

end RauzyN4.OriginalNeighborhoodRelations
