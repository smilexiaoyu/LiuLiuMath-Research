import RauzyN4.LiteralDeformationMaps
import RauzyN4.RelativeNeighborhoodProduction

/-! Consequences on actual subsets: compact connected manifold, unchanged
root germ, retained component retractions, and exact original inclusion
maps. Arbitrary ambient targets are allowed for relation-kernel transport. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
open DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeNeighborhoodConsequences
open RelativeNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {P W V:Set E}(d:Neighborhood P W V)

theorem compact:IsCompact d.complex.space:=(isPolyhedron_space d.complex).isCompact

theorem pathConnected (hP:IsPathConnected P):IsPathConnected d.complex.space:=
  LiteralDeformationMaps.pathConnected d.core_inside d.deformation hP

theorem inclusion_bijective (x:P):
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion d.core_inside) x):=
  LiteralDeformationMaps.original_inclusion_bijective d.core_inside d.deformation x

theorem keeps_root_germ {U:Set E}(hg:P∩U=W∩U):d.complex.space∩U=W∩U:=
  LiteralDeformationMaps.exact_root_germ d.core_inside d.inside hg

theorem generates_source (hP:IsPathConnected P)
    (h:∀x:P,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (d.core_inside.trans d.inside)) x)):
    ∀x:d.complex.space,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion d.inside) x):=by
  obtain ⟨p,hp⟩:=hP.nonempty
  let x0:P:=⟨p,hp⟩
  let j:C(P,d.complex.space):=ContinuousMap.inclusion d.core_inside
  let f:C(d.complex.space,W):=ContinuousMap.inclusion d.inside
  have hbase:Function.Surjective (FundamentalGroup.map f (j x0)):=by
    intro g
    obtain ⟨u,hu⟩:=h x0 g
    refine ⟨FundamentalGroup.map j x0 u,?_⟩
    exact (congrArg (fun f=>f u) (LiteralDeformationMaps.original_kernel_triangle j f x0)).trans hu
  letI:PathConnectedSpace d.complex.space:=isPathConnected_iff_pathConnectedSpace.mp (pathConnected d hP)
  intro x
  exact FinitePathCarrierGroups.surjective_at_other_basepoint f
    (PathConnectedSpace.somePath (j x0) x) hbase

theorem restrict_piece_retraction {T:Set E}(hTP:T⊆P)
    (r:C(W,T))(hr:Function.LeftInverse r (Set.inclusion (hTP.trans (d.core_inside.trans d.inside)))):
    ∃q:C(d.complex.space,T),Function.LeftInverse q (Set.inclusion (hTP.trans d.core_inside)):=
  ⟨r.comp (ContinuousMap.inclusion d.inside),fun x=>hr x⟩

/-- The complete relation kernel is pulled back exactly, not declared zero. -/
theorem kernel_comap {X:Type}[TopologicalSpace X](f:C(d.complex.space,X))(x:P):
    (FundamentalGroup.map f (Set.inclusion d.core_inside x)).ker.comap
      (FundamentalGroup.map (ContinuousMap.inclusion d.core_inside) x)=
    (FundamentalGroup.map (f.comp (ContinuousMap.inclusion d.core_inside)) x).ker:=by
  ext g
  exact (congrArg (fun q=>q g=1)
    (LiteralDeformationMaps.original_kernel_triangle (ContinuousMap.inclusion d.core_inside) f x)).to_iff

theorem original_target_injection_iff {X:Type}[TopologicalSpace X](f:C(d.complex.space,X))(x:P):
    Function.Injective (FundamentalGroup.map f (Set.inclusion d.core_inside x)) ↔
      Function.Injective (FundamentalGroup.map (f.comp (ContinuousMap.inclusion d.core_inside)) x):=
  LiteralDeformationMaps.injectivity_equivalent (ContinuousMap.inclusion d.core_inside) f x (inclusion_bijective d x)

/-- Homotopies created by thickening are already present on the core. -/
theorem loop_homotopies_reflected (x:P)(a b:Path x x):
    (a.map (continuous_inclusion d.core_inside)).Homotopic (b.map (continuous_inclusion d.core_inside)) ↔ a.Homotopic b:=by
  constructor
  · intro h
    apply Path.Homotopic.Quotient.eq.mp
    apply (inclusion_bijective d x).1
    exact Path.Homotopic.Quotient.eq.mpr h
  · exact fun h=>h.map (ContinuousMap.inclusion d.core_inside)

end RauzyN4.RelativeNeighborhoodConsequences
