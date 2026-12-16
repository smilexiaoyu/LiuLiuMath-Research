import RauzyN4.RelativeNeighborhoodConsequences
import RauzyN4.ExactSourceKernel

/-! Choice control for a FIXED finite polyhedral core in a FIXED original
compact source. Any two such neighborhoods admit a smaller common one;
any nested inclusion induces the actual pi1 isomorphism. This is NOT an
end-stability assertion for changing exhaustion cores. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.FixedCoreNeighborhoodComparison
open RelativeNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {P W V V':Set E}

theorem open_control (d:Neighborhood P W V):
    ∃G:Set E,IsOpen G ∧ P⊆G ∧ G∩W⊆d.complex.space:=by
  have hall:∀x:P,∃G:Set E,IsOpen G ∧ x.val∈G ∧ G∩W⊆d.complex.space:=by
    intro x
    exact mem_nhdsWithin.mp (d.neighborhood x.val x.property)
  choose G hG hx hGW using hall
  refine ⟨⋃x:P,G x,isOpen_iUnion hG,?_,?_⟩
  · intro x hxP
    exact mem_iUnion.mpr ⟨⟨x,hxP⟩,hx ⟨x,hxP⟩⟩
  · rintro x ⟨hxU,hxW⟩
    obtain ⟨y,hy⟩:=mem_iUnion.mp hxU
    exact hGW y ⟨hy,hxW⟩

theorem common_refinement (K:Geometry.SimplicialComplex ℝ E)[Finite K.faces]
    (hK:IsCombinatorialManifoldWithBoundary 3 K)(hP:IsPolyhedron P)
    (d:Neighborhood P K.space V)(e:Neighborhood P K.space V')
    (U:Set E)(hU:IsOpen U)(hPU:P⊆U):
    ∃f:Neighborhood P K.space U,f.complex.space⊆d.complex.space∩e.complex.space:=by
  obtain ⟨G,hG,hPG,hGW⟩:=open_control d
  obtain ⟨H,hH,hPH,hHW⟩:=open_control e
  obtain ⟨f⟩:=RelativeNeighborhoodProduction.original_frozen_neighborhood K hK P (U∩G∩H)
    hP (d.core_inside.trans d.inside) ((hU.inter hG).inter hH)
    (fun x hx=>⟨⟨hPU hx,hPG hx⟩,hPH hx⟩)
  let f':Neighborhood P K.space U:={f with small:=fun x hx=>(f.small hx).1.1}
  exact ⟨f',fun x hx=>⟨hGW ⟨(f.small hx).1.2,f.inside hx⟩,
    hHW ⟨(f.small hx).2,f.inside hx⟩⟩⟩

theorem nested_actual_map_bijective (d:Neighborhood P W V)(e:Neighborhood P W V')
    (hde:d.complex.space⊆e.complex.space)(x:P):
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion hde) (Set.inclusion d.core_inside x)):=by
  let j:=ContinuousMap.inclusion d.core_inside
  let f:=ContinuousMap.inclusion hde
  have ht:=LiteralDeformationMaps.original_kernel_triangle j f x
  have he:Function.Bijective ((FundamentalGroup.map f (j x)).comp (FundamentalGroup.map j x)):=by
    rw [ht]
    exact RelativeNeighborhoodConsequences.inclusion_bijective e x
  exact ExactSourceKernel.middle_bijective (FundamentalGroup.map j x) (FundamentalGroup.map f (j x))
    (RelativeNeighborhoodConsequences.inclusion_bijective d x) he

end RauzyN4.FixedCoreNeighborhoodComparison
