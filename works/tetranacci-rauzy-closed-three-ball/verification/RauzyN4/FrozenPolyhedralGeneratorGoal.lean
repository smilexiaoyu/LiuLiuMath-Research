import RauzyN4.RetainedConnectedCarrier
import DifferentialGeometry.Topology.PiecewiseLinear.PLPath

/-! Freeze a finite POLYHEDRAL realization of the existing reconstruction,
with connectors homotopic rel endpoints to the same old connectors, and
loop representatives of exactly the same finite old list. No manifold or
ambient injectivity is a premise or a claimed output. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PolyhedralGeneratorGoal
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation RetainedConnectedCarrier
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {U S:Set E}{C:MultiCoreIn U}{x:C.carrier}

structure Realization (d:Result S C x) where
  connectors:∀c:ConnectedComponents d.terminal.carrier,Path (Set.inclusion C.inside x)
    (Set.inclusion (pieceInside d c) (d.anchors c))
  connectors_PL:∀c,IsPLPath (connectors c)
  connectors_same:∀c,(d.connectors c).Homotopic (connectors c)
  loops:Fin d.loops.length→Path (Set.inclusion C.inside x) (Set.inclusion C.inside x)
  loops_PL:∀j,IsPLPath (loops j)
  loops_same:∀j,Path.Homotopic.Quotient.mk (loops j)=d.loops.get j

def Realization.carrier {d:Result S C x}(R:Realization d):Set E:=
  FinitePathCarrier.carrier (pieceSet d) (pieceInside d) (Set.inclusion C.inside x) d.anchors R.connectors R.loops

def Realization.inside {d:Result S C x}(R:Realization d):R.carrier⊆U:=FinitePathCarrier.inside _ _ _ _ _ _

def FrozenPolyhedralGenerator:Prop:=
  ∀(U:Set E)(S:Set E)(C:MultiCoreIn U)(he:C.carrier=U)(x:C.carrier)(d:Result S C x),
    ∃R:Realization d,IsPolyhedron R.carrier ∧ IsPathConnected R.carrier ∧
      (∀y:R.carrier,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion R.inside) y)) ∧
      d.terminal.carrier⊆R.carrier ∧
      R.carrier∩d.neighborhood=C.carrier∩d.neighborhood

end RauzyN4.PolyhedralGeneratorGoal
