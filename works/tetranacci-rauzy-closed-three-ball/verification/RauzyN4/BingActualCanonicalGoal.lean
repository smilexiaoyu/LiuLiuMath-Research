import RauzyN4.BingActualInitialPLRealization
import RauzyN4.R148AdaptiveCanonicalTransport

/-! Exact final-goal connection for the actual initial PL realization.
The sole remaining input is the existing canonical Geometry family; this
file does not assert that those tables have already been instantiated. -/
noncomputable section

namespace RauzyN4.BingActualCanonicalGoal

open BingActualInitialPLRealization R148AdaptiveCanonicalTransport
open R148AdaptiveFiniteGeometry

set_option autoImplicit false
set_option Elab.async false

/-- No ambient map, approximation, boundary embedding, convergence,
contact-reflection or interior-exhaustion hypothesis remains here.  The
existing finite canonical Geometry producer is the one remaining argument. -/
theorem closed_three_ball_of_actual_canonical_tables
    (tables : ∀ d : ℕ, Nonempty (Geometry ambientInitial (canonical ambientInitial d))) :
    Goals.ClosedThreeBall :=
  original_closed_three_ball_of_canonical_tables ambientInitial_advances tables

end RauzyN4.BingActualCanonicalGoal
