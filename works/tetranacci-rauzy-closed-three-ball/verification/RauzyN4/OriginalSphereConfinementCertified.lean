import RauzyN4.CapLeafLayerConfinement

/-! Certified geometric progress in the original terminal branch. We use
ChartwiseSphereFilling only where it is stated or produced by the existing
cap tree. Neither trivial ambient pi1 nor completion is claimed resolved. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalSphereConfinementCertified
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalSphereConfinementGoal
open OriginalTerminalTailFilling
set_option autoImplicit false
set_option Elab.async false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_confinement : FrozenOriginalSphereConfinement:=
  original_frozen_confinement_goal

theorem original_frozen_terminal_tail_filling : FrozenOriginalTerminalTailFilling:=
  original_frozen_terminal_filling_goal

theorem original_frozen_late_interlayer_filling :
    OriginalLateLayerFillingGoal.FrozenOriginalLateLayerSphereFilling:=
  OriginalLayerSphereFilling.original_frozen_late_layers

/-- The anchor is fixed before all later stages, all original labels, all
spheres and all actual fillings. The ball is not replaced during descent. -/
theorem original_all_chart_confinement (O:Set SphereThree)(hO:ControlledDomain O)
    (b:O)[Nontrivial (FundamentalGroup O b)] :
    ∀p:SphereThree,∀hp:p∉O,∃N:ℕ,∀n:ℕ,N≤n →
      AllFillingsConfined O hO p (sequence O hO p hp n) := by
  intro p hp
  exact OriginalBallConfinement.one_anchor_for_all_later_fillings O hO p hp b

/-- The stage may depend on the chosen omitted-point chart. This theorem
does not identify chart transitions with PL maps. -/
theorem original_terminal_chart_alternative (O:Set SphereThree)(hO:ControlledDomain O)
    (hSF:ChartwiseSphereFilling O)(b:O) :
    Subsingleton (FundamentalGroup O b) ∨
      ∀p:SphereThree,∀hp:p∉O,∃N:ℕ,∀n:ℕ,N≤n →
        TailSphereFilling O hO p (sequence O hO p hp n) := by
  rcases subsingleton_or_nontrivial (FundamentalGroup O b) with ht|hn
  · exact Or.inl ht
  · right
    letI:=hn
    intro p hp
    obtain ⟨N,hN⟩:=actual_uniform_nontrivial_terminal_tails O hO p hp b hSF
    exact ⟨N,fun n hn=> (hN n hn).2⟩

/-- Any actual compact end data can be placed in one of the now sphere-
filling finite original layers. This does not assert pi1 injectivity of the
whole layer or a connected compact pi1-isomorphism core. -/
theorem actual_irreducible_layer_around_compact_data
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (b:O)[Nontrivial (FundamentalGroup O b)](hSF:ChartwiseSphereFilling O) :
    ∃N:ℕ,∀m:ℕ,N ≤ m → ∀i:OriginalComplementComponents.Index O,
      ∀K:Set SphereThree,IsCompact K →
      K⊆OriginalIncompressibleEndSurfaces.closedEndBranch (sequence O hO p hp m) i →
      ∃n:ℕ,m < n ∧ K⊆OriginalCompactLayer.carrier
        (sequence O hO p hp m) (sequence O hO p hp n) i ∧
        OriginalLateLayerFillingGoal.LayerSphereFilling
          (sequence O hO p hp m) (sequence O hO p hp n) := by
  obtain ⟨N,hN⟩:=OriginalLayerSphereFilling.original_frozen_late_layers
    O hO p hp b hSF inferInstance
  refine ⟨N,?_⟩
  intro m hm i K hK hKB
  obtain ⟨n,hmn,hn⟩:=OriginalLayerExhaustion.compact_capture O hO p hp m i K hK hKB
  exact ⟨n,hmn,hn,hN m hm n hmn⟩

end RauzyN4.OriginalSphereConfinementCertified
