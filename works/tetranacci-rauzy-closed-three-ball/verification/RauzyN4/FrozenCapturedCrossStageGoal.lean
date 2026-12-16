import RauzyN4.FrozenCrossStageDiskGoal

/-! A uniform ORIGINAL core-or-disk alternative. The later index is chosen
before all later stages and all labels. In the good case both the genuine
finite core and the genuine later surface induce isomorphisms on the
specified original groups. No product or completion follows by definition. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.CapturedCrossStageGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerMaps CrossStageGoal CrossStageDiskGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def GenuineCoreAndSurface (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O):Prop:=
  (∀x:carrier C D i,Function.Bijective (FundamentalGroup.map (layerToBranch C D i) x)) ∧
  (∀b:surface D i,Function.Bijective (FundamentalGroup.map (surfaceToBranch D i) b)) ∧
  (∀x:closedEndBranch D i,Function.Injective (FundamentalGroup.map (transition C D hCD i) x))

def FrozenUniformOriginalCoreOrDisk:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ),
    ∃N:ℕ,m < N ∧ ∀n:ℕ,N ≤ n → ∀i:Index O,
      ∃hmn:m < n,
        GenuineCoreAndSurface (sequence O hO p hp m) (sequence O hO p hp n)
          (OriginalLayerExhaustion.strict_nested O hO p hp hmn) i ∨
        FiniteLateObstruction (sequence O hO p hp m) (sequence O hO p hp n)
          (OriginalLayerExhaustion.strict_nested O hO p hp hmn) i

end RauzyN4.CapturedCrossStageGoal
