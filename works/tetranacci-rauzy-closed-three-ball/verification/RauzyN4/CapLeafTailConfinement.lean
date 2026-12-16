import RauzyN4.CleanTerminalTailFilling

/-! All terminal leaves of the ACTUAL finite cap tree are handled with one
common tail stage. The sphere-filling input is produced by the accepted cap
tree, not requested again. The trivial ambient pi1 branch remains explicit. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.CapLeafTailConfinement
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalCleanEndExhaustion
open OriginalSphereConfinementGoal OriginalTerminalTailFilling CleanTerminalTailFilling
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}

def leafDomain (t:CapTree O)(i:Fin t.leaves.length):Set SphereThree:=t.leaves.get i

def leafControl (t:CapTree O)(i:Fin t.leaves.length):ControlledDomain (leafDomain t i):=
  (t.leaf_domains _ (List.get_mem t.leaves i)).1

def leafPole (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length):SphereThree:=
  Classical.choose (t.leaf_proper hp _ (List.get_mem t.leaves i))

theorem leafPole_outside (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length):
    leafPole t hp i∉leafDomain t i :=
  Classical.choose_spec (t.leaf_proper hp _ (List.get_mem t.leaves i))

def leafBase (t:CapTree O)(i:Fin t.leaves.length):leafDomain t i:=
  ⟨Classical.choose (leafControl t i).path_connected.nonempty,
    Classical.choose_spec (leafControl t i).path_connected.nonempty⟩

def LeafAlternative (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length)(n:ℕ):Prop:=
  Subsingleton (FundamentalGroup (leafDomain t i) (leafBase t i)) ∨
    TailSphereFilling (leafDomain t i) (leafControl t i) (leafPole t hp i)
      (cleanSequence _ _ _ (leafPole_outside t hp i) n)

theorem one_stage_for_all_actual_cap_leaves (t:CapTree O)(hp:Oᶜ.Nonempty):
    ∃N:ℕ,∀n:ℕ,N≤n → ∀i:Fin t.leaves.length,LeafAlternative t hp i n := by
  have each(i:Fin t.leaves.length):∃N:ℕ,∀n:ℕ,N≤n → LeafAlternative t hp i n:=by
    have hSF:ChartwiseSphereFilling (leafDomain t i):=
      (t.leaf_domains _ (List.get_mem t.leaves i)).2
    rcases original_frozen_terminal_filling_goal (leafDomain t i) (leafControl t i)
      (leafPole t hp i) (leafPole_outside t hp i) (leafBase t i) hSF with ht|hfill
    · exact ⟨0,fun _ _=>Or.inl ht⟩
    · obtain ⟨N,hN⟩:=hfill
      exact ⟨N,fun n hn=>Or.inr (filling_clean _ _ _ (leafPole_outside t hp i) _ (hN n hn))⟩
  choose threshold hthreshold using each
  refine ⟨Finset.univ.sup threshold,?_⟩
  intro n hn i
  exact hthreshold i n ((Finset.le_sup (f:=threshold) (Finset.mem_univ i)).trans hn)

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_cap_tree_tail_alternative
    (q:ℕ)(A:Finset GCell)(hA:∀c∈A,GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (carrier A)) :
    let U:=planeToSphere '' pathComponentIn (interior (carrier A)) x
    ∃(t:CapTree U)(hp:Uᶜ.Nonempty)(N:ℕ),
      ∀n:ℕ,N≤n → ∀i:Fin t.leaves.length,LeafAlternative t hp i n := by
  let U:=planeToSphere '' pathComponentIn (interior (carrier A)) x
  obtain ⟨t⟩:=exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp:Uᶜ.Nonempty:=by
    refine ⟨infinity,?_⟩
    rintro ⟨y,_,he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨N,hN⟩:=one_stage_for_all_actual_cap_leaves t hp
  exact ⟨t,hp,N,hN⟩

end RauzyN4.CapLeafTailConfinement
