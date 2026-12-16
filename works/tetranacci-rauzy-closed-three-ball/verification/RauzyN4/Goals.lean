import RauzyN4.RootPointAtlas
import RauzyN4.StableChart
import RauzyN4.CanonicalRoot

/-! Target definitions for the requested complete n=4 standard classification.
These are DEFINITIONS of targets, not theorems and not assumed hypotheses.
TwentyFourRootPairArcs now has the proved witness twenty_four_root_pair_arcs.
No unproved target is consumed as a hypothesis in the original geometry. -/
noncomputable section
open Set Metric
namespace RauzyN4.Goals

def ClosedThreeBall : Prop :=
  Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ originalTile)

def RelativeBoundarySphere : Prop :=
  Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ frontier (planeTranslate 0))

def TwelveRootDisks : Prop := ∀ q ∈ twelveRoots,
  Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ↥(originalTile ∩ translatedTile q))

def TwentyFourRootPairArcs : Prop := ∀ U ∈ nonpointRootFamilies,U.card=2 →
  Nonempty (Icc (0 : ℝ) 1 ≃ₜ rootJointSet U)

/-- This is stronger than an abstract three-ball homeomorphism. It is ALSO
an unproved target in this checkpoint. -/
def AmbientThreeBall : Prop := ∃ h : stablePlane ≃ₜ EuclideanSpace ℝ (Fin 3),
  h '' planeTranslate 0=closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

end RauzyN4.Goals
