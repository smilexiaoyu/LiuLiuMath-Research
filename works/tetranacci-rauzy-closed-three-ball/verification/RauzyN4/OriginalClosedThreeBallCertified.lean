import RauzyN4.R148LiteralClosedBallFromReference
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option Elab.async false

namespace RauzyN4.OriginalClosedThreeBallCertified

/-- The original infinite-address Rauzy set is a topological closed three-ball.
There are no geometric or ballness assumptions. -/
theorem originalTile_closedThreeBall :
    Nonempty
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        RauzyN4.originalTile) :=
  RauzyN4.R148LiteralClosedBallFromReference.closedThreeBall

theorem closedThreeBall : RauzyN4.Goals.ClosedThreeBall :=
  originalTile_closedThreeBall

end RauzyN4.OriginalClosedThreeBallCertified

#print RauzyN4.Goals.ClosedThreeBall
#print RauzyN4.originalTile
#print RauzyN4.OriginalClosedThreeBallCertified.originalTile_closedThreeBall
#print RauzyN4.OriginalClosedThreeBallCertified.closedThreeBall
#print axioms RauzyN4.OriginalClosedThreeBallCertified.originalTile_closedThreeBall
#print axioms RauzyN4.OriginalClosedThreeBallCertified.closedThreeBall

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns := Name.str (Name.str Name.anonymous "RauzyN4") "OriginalClosedThreeBallCertified"
  let allowed : List Name :=
    [Name.str Name.anonymous "propext",
     Name.str (Name.str Name.anonymous "Classical") "choice",
     Name.str (Name.str Name.anonymous "Quot") "sound"]
  for n in [Name.str ns "originalTile_closedThreeBall", Name.str ns "closedThreeBall"] do
    let some ci := env.find? n | throwError "MISSING_FINAL_TARGET {n}"
    unless ci.isTheorem do throwError "NOT_THEOREM {n}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_OR_PARTIAL_FINAL_TARGET {n}"
    let axs ← collectAxioms n
    for ax in axs do
      unless allowed.contains ax do throwError "UNPAID_FINAL_AXIOM {ax} IN {n}"
  logInfo "EXACT_ORIGINAL_TOPOLOGICAL_CLOSED_BALL_CONSUMER_PASS"
  logInfo "FINAL_UNPAID_AXIOMS 0"
