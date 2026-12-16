import RauzyN4.ActualTerminalAmbientInjectivity

/-! A graph-cover object tied to the complete actual boundary.

The two closed pieces are specified in advance.  The open pieces must be
the two neighborhoods of one collar of their literal interface.  The
intersection is the entire actual collar range, not a freely chosen cover.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen
open RauzyN4.TerminalCollarPrimitives

namespace RauzyN4.TerminalBoundaryGraphData

set_option autoImplicit false
set_option Elab.async false

universe u

structure CollaredGraphCover {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    (e : S → X) (P Q : Set X) where
  collar : ThreeManifold.TwoSidedCollar e
  closed_cover : P ∪ Q = univ
  closed_meet : P ∩ Q = Set.range e
  left_regular : closure (P \ Q) = P
  right_regular : closure (Q \ P) = Q
  left_side : ∀ p : S × ℝ, collar.toFun p ∈ P ↔ p.2 ≤ 0
  right_side : ∀ p : S × ℝ, collar.reverse.toFun p ∈ Q ↔ p.2 ≤ 0
  open_cover : (domainNeighborhood collar) P ∪
    (domainNeighborhood collar.reverse) Q = univ
  open_meet : (domainNeighborhood collar) P ∩
    (domainNeighborhood collar.reverse) Q = collar.range
  left_injective : ∀ z : ↑((domainNeighborhood collar) P ∩
      (domainNeighborhood collar.reverse) Q),
    Function.Injective (FundamentalGroup.map
      (interToLeft ((domainNeighborhood collar) P)
        ((domainNeighborhood collar.reverse) Q)) z)
  right_injective : ∀ z : ↑((domainNeighborhood collar) P ∩
      (domainNeighborhood collar.reverse) Q),
    Function.Injective (FundamentalGroup.map
      (interToRight ((domainNeighborhood collar) P)
        ((domainNeighborhood collar.reverse) Q)) z)

namespace CollaredGraphCover

variable {S X : Type u} [TopologicalSpace S] [TopologicalSpace X]
    {e : S → X} {P Q : Set X} (D : CollaredGraphCover e P Q)

def leftOpen : Set X := (domainNeighborhood D.collar) P
def rightOpen : Set X := (domainNeighborhood D.collar.reverse) Q

theorem leftOpen_isOpen : IsOpen D.leftOpen := isOpen_domainNeighborhood D.collar P
theorem rightOpen_isOpen : IsOpen D.rightOpen :=
  isOpen_domainNeighborhood D.collar.reverse Q

include D

theorem leftClosed : IsClosed P := D.left_regular ▸ isClosed_closure
theorem rightClosed : IsClosed Q := D.right_regular ▸ isClosed_closure

theorem leftFrontier : frontier P = Set.range e :=
  (frontier_eq_inter_of_closure_sdiff_eq D.closed_cover
    D.left_regular D.right_regular).trans D.closed_meet

theorem rightFrontier : frontier Q = Set.range e :=
  (frontier_eq_inter_of_closure_sdiff_eq
    ((union_comm Q P).trans D.closed_cover) D.right_regular D.left_regular).trans
      ((inter_comm Q P).trans D.closed_meet)

def leftInclusion : C(P, D.leftOpen) :=
  (domainInclusion D.collar) D.leftClosed D.leftFrontier.subset

def rightInclusion : C(Q, D.rightOpen) :=
  (domainInclusion D.collar.reverse) D.rightClosed D.rightFrontier.subset

def leftRetraction : C(D.leftOpen, P) := (domainRetraction D.collar) D.left_side
def rightRetraction : C(D.rightOpen, Q) :=
  (domainRetraction D.collar.reverse) D.right_side

theorem left_retraction_inclusion : Function.LeftInverse D.leftRetraction D.leftInclusion :=
  (domainRetraction_leftInverse D.collar) D.leftClosed D.leftFrontier.subset D.left_side

theorem right_retraction_inclusion : Function.LeftInverse D.rightRetraction D.rightInclusion :=
  (domainRetraction_leftInverse D.collar.reverse) D.rightClosed D.rightFrontier.subset D.right_side

end CollaredGraphCover

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

def actualCoreSide (T : MixedCoreGoal.MultiCoreIn U) : Set U :=
  ((↑) : U → E) ⁻¹' T.carrier

def actualExteriorSide (T : MixedCoreGoal.MultiCoreIn U) : Set U :=
  ((↑) : U → E) ⁻¹' (interior T.carrier)ᶜ

abbrev ActualTerminalGraphCover (T : MixedCoreGoal.MultiCoreIn U) :=
  CollaredGraphCover (ActualTerminalBoundaryCollar.boundaryToAmbient T)
    (actualCoreSide T) (actualExteriorSide T)

end RauzyN4.TerminalBoundaryGraphData
