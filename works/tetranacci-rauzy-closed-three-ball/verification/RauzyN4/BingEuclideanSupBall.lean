import DifferentialGeometry.Topology.Simplex.NormedBall
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Change only the norm of the final compact source ball. Both maps below
are the already paid standard-simplex-to-normed-ball homeomorphisms. -/
noncomputable section
open Set Metric

namespace RauzyN4.BingEuclideanSupBall

set_option autoImplicit false

def euclideanSupClosedBallHomeomorph (n : ℕ) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      closedBall (0 : Fin n → ℝ) 1 :=
  (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
    (EuclideanSpace.equiv (Fin n) ℝ).symm).symm.trans
      (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
        (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)))

end RauzyN4.BingEuclideanSupBall
