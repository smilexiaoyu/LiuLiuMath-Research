import RauzyN4.OriginalGeometricEngulfingCertified
import RauzyN4.OriginalBallInfinity

/-! The old trivial-pi1 leaf exception is replaced by actual geometry.
Each original cap leaf has EITHER a nested compact-cofinal ball exhaustion
with original pi1-cores and infinity control, OR late original clean-layer
sphere filling. One threshold works for every obstructed leaf. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.GeometricCapLeafAlternatives
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalCleanEndExhaustion
open OriginalSphereConfinementGoal OriginalLateLayerFillingGoal
open GeometricEngulfingGoal OriginalGeometricEngulfingCertified CapLeafTailConfinement
open BallInfinityGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}

def LeafGeometry (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length)(N:ℕ):Prop:=
  (∃e:OriginalBallExhaustion (leafDomain t i) (leafPole t hp i),
    SimplyConnectedSpace (leafDomain t i) ∧ OriginalOneConnectedAtInfinity (leafDomain t i)) ∨
  (PersistentBallObstruction (leafDomain t i) (leafControl t i) (leafPole t hp i)
      (leafPole_outside t hp i) N ∧
    ∀m:ℕ,N ≤ m →
      TailSphereFilling (leafDomain t i) (leafControl t i) (leafPole t hp i)
        (cleanSequence _ _ _ (leafPole_outside t hp i) m) ∧
      ∀n:ℕ,m < n → LayerSphereFilling
        (cleanSequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) m)
        (cleanSequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) n))

theorem leaf_geometry_mono (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length)
    {N M:ℕ}(hNM:N≤M)(h:LeafGeometry t hp i N):LeafGeometry t hp i M:=by
  rcases h with he|⟨ho,hf⟩
  · exact Or.inl he
  · exact Or.inr ⟨fun n hn=>ho n (hNM.trans hn),fun m hm=>hf m (hNM.trans hm)⟩

theorem each_actual_leaf (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length):
    ∃N:ℕ,LeafGeometry t hp i N:=by
  have hSF:ChartwiseSphereFilling (leafDomain t i):=(t.leaf_domains _ (List.get_mem t.leaves i)).2
  rcases original_frozen_dichotomy (leafDomain t i) (leafControl t i)
    (leafPole t hp i) (leafPole_outside t hp i) with he|ha
  · obtain ⟨e⟩:=he
    exact ⟨0,Or.inl ⟨e,BallExhaustionPi1Cores.original_simplyConnected (leafControl t i) e,
      OriginalBallInfinity.actual_compact_obstacle_zero_maps _ (leafControl t i) _ (leafPole_outside t hp i) e⟩⟩
  · obtain ⟨N,hob,hconf⟩:=ha
    refine ⟨N,Or.inr ⟨hob,?_⟩⟩
    intro m hm
    have hf:=OriginalTerminalTailFilling.tail_filling_of_confined _ (leafControl t i) _
      (leafPole_outside t hp i) hSF _ (hconf m hm)
    have hc:=CleanTerminalTailFilling.filling_clean _ (leafControl t i) _ (leafPole_outside t hp i) _ hf
    exact ⟨hc,fun n _=>OriginalLayerSphereFilling.layer_filling_of_earlier_tail _ _
      (leafPole_outside t hp i) hc⟩

theorem one_stage_for_all_actual_leaves (t:CapTree O)(hp:Oᶜ.Nonempty):
    ∃N:ℕ,∀i:Fin t.leaves.length,LeafGeometry t hp i N:=by
  choose threshold hthreshold using each_actual_leaf t hp
  refine ⟨Finset.univ.sup threshold,?_⟩
  intro i
  exact leaf_geometry_mono t hp i (Finset.le_sup (f:=threshold) (Finset.mem_univ i)) (hthreshold i)

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_cap_tree_geometric_alternative
    (q:ℕ)(A:Finset GCell)(hA:∀c∈A,GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (carrier A)):
    let U:=planeToSphere '' pathComponentIn (interior (carrier A)) x
    ∃(t:CapTree U)(hp:Uᶜ.Nonempty)(N:ℕ),
      ∀i:Fin t.leaves.length,LeafGeometry t hp i N:=by
  let U:=planeToSphere '' pathComponentIn (interior (carrier A)) x
  obtain ⟨t⟩:=exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp:Uᶜ.Nonempty:=by
    refine ⟨infinity,?_⟩
    rintro ⟨y,_,he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨N,hN⟩:=one_stage_for_all_actual_leaves t hp
  exact ⟨t,hp,N,hN⟩

end RauzyN4.GeometricCapLeafAlternatives
