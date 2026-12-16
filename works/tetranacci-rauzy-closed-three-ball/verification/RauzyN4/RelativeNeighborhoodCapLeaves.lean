import RauzyN4.OriginalRelativeNeighborhoodCertified

/-! The SAME original n4 cap tree now supplies actual compact connected
PL manifold generator neighborhoods. No end faithfulness or completion is
obtained by renaming these neighborhoods; ball-completion leaves are reused. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeNeighborhoodCapLeaves
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalLayerPolyhedron OriginalRetractiveLayer RelativeNeighborhoodGoal OriginalNeighborhoodGoal
open CapLeafTailConfinement PolyhedralGeneratorGoal GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}

def LeafData (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length)(M:ℕ):Prop:=
  CompletionBoundaryCharts.HasBoundaryCompletion (leafDomain t i) ∨
  ∀m:ℕ,M ≤ m → ∃N:ℕ,m < N ∧ ∀n:ℕ,N ≤ n → ∀j:Index (leafDomain t i),
    let C:=sequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) m
    let D:=sequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) n
    ∀b:coordinateCarrier C D j,∃(d:Reduction C D j b)(R:Realization d.data)
      (T:Neighborhood R.carrier d.source.carrier univ),OriginalFacts C D j b d R T ∧
      (∀x:image C D j b d R T,Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (inOriginalEnd C D j b d R T)) x)) ∧
      OriginalRetainedLayerGoal.RetainedOriginalData C D j b d.toRetained.toReduction

theorem each_actual_leaf (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length):∃M:ℕ,LeafData t hp i M:=by
  by_cases h:BallEngulfing (leafDomain t i) (leafPole t hp i)
  · exact ⟨0,Or.inl (OriginalBallUnionCertified.original_frozen_boundary_completion
      (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i)
      (OriginalEngulfingExhaustion.exhaustion _ (leafControl t i) _ (leafPole_outside t hp i) h))⟩
  · have hSF:ChartwiseSphereFilling (leafDomain t i):=(t.leaf_domains _ (List.get_mem t.leaves i)).2
    obtain ⟨M,hM⟩:=OriginalRelativeNeighborhoodCertified.original_frozen_uniform
      _ (leafControl t i) _ (leafPole_outside t hp i) hSF h
    exact ⟨M,Or.inr hM⟩

theorem one_stage_all_actual_leaves (t:CapTree O)(hp:Oᶜ.Nonempty):∃M:ℕ,∀i:Fin t.leaves.length,LeafData t hp i M:=by
  choose threshold hthreshold using each_actual_leaf t hp
  refine ⟨Finset.univ.sup threshold,?_⟩
  intro i
  rcases hthreshold i with hc|hd
  · exact Or.inl hc
  · exact Or.inr (fun m hm=>hd m ((Finset.le_sup (f:=threshold) (Finset.mem_univ i)).trans hm))

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_relative_manifold_generation (q:ℕ)(A:Finset GCell)(hA:∀c∈A,GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (carrier A)):
    let U:=planeToSphere '' pathComponentIn (interior (carrier A)) x
    ∃(t:CapTree U)(hp:Uᶜ.Nonempty)(M:ℕ),∀i:Fin t.leaves.length,LeafData t hp i M:=by
  let U:=planeToSphere '' pathComponentIn (interior (carrier A)) x
  obtain ⟨t⟩:=exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp:Uᶜ.Nonempty:=by
    refine ⟨infinity,?_⟩
    rintro ⟨y,_,he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨M,hM⟩:=one_stage_all_actual_leaves t hp
  exact ⟨t,hp,M,hM⟩

end RauzyN4.RelativeNeighborhoodCapLeaves
