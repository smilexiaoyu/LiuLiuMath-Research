import RauzyN4.FrozenOriginalIrreducibleCoreGoal

/-! Actual original irreducible relative cores, with the old root and end
generation. This closes the previously unpaid whole-new-core sphere
filling obligation. The original TerminalCompletion remains a separate
global existence theorem. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalIrreducibleCoreCertified
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents OriginalLayerPolyhedron
open OriginalRetractiveLayer PolyhedralGeneratorGoal RelativeNeighborhoodGoal
open OriginalNeighborhoodGoal RelativeCavityPL GeometricEngulfingGoal
open OriginalIrreducibleCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_terminal_core_repair:FrozenTerminalCoreRepair:=by
  intro O hO p hp hSF hno
  obtain ⟨M₀,_,hconf⟩:=OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  obtain ⟨M₁,hM₁⟩:=OriginalRelativeNeighborhoodCertified.original_frozen_uniform O hO p hp hSF hno
  refine ⟨max M₀ M₁,?_⟩
  intro m hm
  have hm₀:M₀ ≤ m:=(le_max_left _ _).trans hm
  have hm₁:M₁ ≤ m:=(le_max_right _ _).trans hm
  obtain ⟨N,hmN,hN⟩:=hM₁ m hm₁
  refine ⟨N,hmN,?_⟩
  intro n hn i
  dsimp only
  intro b
  obtain ⟨d,R,T,_,hg,hr⟩:=hN n hn i b
  let C:=sequence O hO p hp m
  let D:=sequence O hO p hp n
  have hfill:=OriginalLayerSphereFilling.layer_filling_of_earlier_tail C D hp
    (OriginalTerminalTailFilling.tail_filling_of_confined O hO p hp hSF C (hconf m hm₀))
  obtain ⟨H⟩:=OriginalCavityCore.produce C D i b d R T
  exact ⟨d,R,T,H,OriginalCavityCore.all_facts C D i b d R T H hfill hg,hr⟩

open R148ActualSphereCompactification CapLeafTailConfinement

def LeafData {O:Set SphereThree}(t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length)(M:ℕ):Prop:=
  CompletionBoundaryCharts.HasBoundaryCompletion (leafDomain t i) ∨
  DomainData (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) M

theorem each_actual_leaf {O:Set SphereThree}(t:CapTree O)(hp:Oᶜ.Nonempty)
    (i:Fin t.leaves.length):∃M:ℕ,LeafData t hp i M:=by
  by_cases h:BallEngulfing (leafDomain t i) (leafPole t hp i)
  · exact ⟨0,Or.inl (OriginalBallUnionCertified.original_frozen_boundary_completion
      (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i)
      (OriginalEngulfingExhaustion.exhaustion _ (leafControl t i) _ (leafPole_outside t hp i) h))⟩
  · have hSF:ChartwiseSphereFilling (leafDomain t i):=(t.leaf_domains _ (List.get_mem t.leaves i)).2
    obtain ⟨M,hM⟩:=original_terminal_core_repair
      _ (leafControl t i) _ (leafPole_outside t hp i) hSF h
    exact ⟨M,Or.inr hM⟩

theorem one_stage_all_actual_leaves {O:Set SphereThree}(t:CapTree O)(hp:Oᶜ.Nonempty):
    ∃M:ℕ,∀i:Fin t.leaves.length,LeafData t hp i M:=by
  choose threshold hthreshold using each_actual_leaf t hp
  refine ⟨Finset.univ.sup threshold,?_⟩
  intro i
  rcases hthreshold i with hc|hd
  · exact Or.inl hc
  · exact Or.inr (fun m hm=>hd m ((Finset.le_sup (f:=threshold) (Finset.mem_univ i)).trans hm))

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_irreducible_relative_cores (q:ℕ)(A:Finset GCell)(hA:∀c∈A,GlobalStops q c)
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

end RauzyN4.OriginalIrreducibleCoreCertified
