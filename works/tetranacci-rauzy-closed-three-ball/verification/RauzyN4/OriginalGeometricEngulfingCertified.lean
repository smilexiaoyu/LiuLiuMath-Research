import RauzyN4.OriginalEngulfingExhaustion
import RauzyN4.OriginalGeometricConfinement
import RauzyN4.BallExhaustionPi1Cores

/-! The algebraic trivial/nontrivial pi1 split is removed. Every original
controlled domain has either an ACTUAL cofinal nested ball exhaustion or
a fixed compact geometric obstruction controlling every later original
labelled tail. With terminal sphere filling, it controls all finite layers. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalGeometricEngulfingCertified
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalSphereConfinementGoal
open GeometricEngulfingGoal OriginalEngulfingExhaustion OriginalGeometricConfinement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem original_frozen_dichotomy:FrozenOriginalEngulfingDichotomy:=by
  intro O hO p hp
  by_cases h:BallEngulfing O p
  · exact Or.inl ⟨exhaustion O hO p hp h⟩
  · exact Or.inr (eventual_geometric_anchor O hO p hp h)

theorem original_frozen_terminal_alternative:FrozenOriginalTerminalGeometricAlternative:=by
  intro O hO p hp hSF
  rcases original_frozen_dichotomy O hO p hp with he|ha
  · exact Or.inl he
  · obtain ⟨N,_,hN⟩:=ha
    refine Or.inr ⟨N,?_⟩
    intro m hm
    have hf:=OriginalTerminalTailFilling.tail_filling_of_confined O hO p hp hSF _ (hN m hm)
    exact ⟨hf,fun n _=>OriginalLayerSphereFilling.layer_filling_of_earlier_tail _ _ hp hf⟩

theorem alternatives_disjoint (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(e:OriginalBallExhaustion O p)(N:ℕ) :
    ¬PersistentBallObstruction O hO p hp N:=by
  intro hN
  obtain ⟨n,hn⟩:=e.cofinal (sequence O hO p hp N).carrier
    (core_compact _) (sequence O hO p hp N).inside
  exact hN N le_rfl (e.ball n) (e.compact n) (e.pl n) (e.inside n) (hn.trans interior_subset)

/-- Even when ambient pi1 is trivial, the output is no longer an empty
Subsingleton branch: it is actual ball exhaustion OR the same late-layer
sphere filling theorem, both in the original fixed chart. -/
theorem trivial_pi1_geometric_alternative (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(b:O)[Subsingleton (FundamentalGroup O b)]
    (hSF:ChartwiseSphereFilling O) :
    Nonempty (OriginalBallExhaustion O p) ∨
      ∃N:ℕ,∀m:ℕ,N ≤ m → ∀n:ℕ,m < n →
        OriginalLateLayerFillingGoal.LayerSphereFilling
          (sequence O hO p hp m) (sequence O hO p hp n):=by
  rcases original_frozen_terminal_alternative O hO p hp hSF with he|ha
  · exact Or.inl he
  · obtain ⟨N,hN⟩:=ha
    exact Or.inr ⟨N,fun m hm n hmn=>(hN m hm).2 n hmn⟩

end RauzyN4.OriginalGeometricEngulfingCertified
