import RauzyN4.OriginalLayerSphereFilling

/-! One common stage for every nontrivial-pi1 terminal leaf, every later
finite compact interlayer, every original end label, and every interior PL
sphere. Trivial-pi1 leaves are explicitly retained as the other branch. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.CapLeafLayerConfinement
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalCleanEndExhaustion OriginalLateLayerFillingGoal
open CapLeafTailConfinement OriginalLayerSphereFilling
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}

def LeafLayerAlternative (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length)(m n:ℕ):Prop:=
  Subsingleton (FundamentalGroup (leafDomain t i) (leafBase t i)) ∨
    LayerSphereFilling
      (cleanSequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) m)
      (cleanSequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) n)

theorem one_stage_for_all_actual_leaf_layers (t:CapTree O)(hp:Oᶜ.Nonempty):
    ∃N:ℕ,∀m:ℕ,N ≤ m → ∀n:ℕ,m < n →
      ∀i:Fin t.leaves.length,LeafLayerAlternative t hp i m n := by
  obtain ⟨N,hN⟩:=one_stage_for_all_actual_cap_leaves t hp
  refine ⟨N,?_⟩
  intro m hm n _ i
  rcases hN m hm i with ht|hf
  · exact Or.inl ht
  · exact Or.inr (layer_filling_of_earlier_tail _ _ (leafPole_outside t hp i) hf)

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_cap_tree_layer_filling
    (q:ℕ)(A:Finset GCell)(hA:∀c∈A,GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (carrier A)) :
    let U:=planeToSphere '' pathComponentIn (interior (carrier A)) x
    ∃(t:CapTree U)(hp:Uᶜ.Nonempty)(N:ℕ),
      ∀m:ℕ,N ≤ m → ∀n:ℕ,m < n →
        ∀i:Fin t.leaves.length,LeafLayerAlternative t hp i m n := by
  let U:=planeToSphere '' pathComponentIn (interior (carrier A)) x
  obtain ⟨t⟩:=exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp:Uᶜ.Nonempty:=by
    refine ⟨infinity,?_⟩
    rintro ⟨y,_,he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨N,hN⟩:=one_stage_for_all_actual_leaf_layers t hp
  exact ⟨t,hp,N,hN⟩

end RauzyN4.CapLeafLayerConfinement
