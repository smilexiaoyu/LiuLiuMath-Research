import LiuClassification.ClassificationCore
import LiuClassification.Two
import ThreeBall
import FourBall
import LiuClassification.NonballCore

/-!
The Liu n-bonacci Rauzy closed-ball classification.
The name records this project's integrated theorem; classical low-order attribution
is given in the accompanying manuscript. The tile is the genuine fixed-word
prefix closure, and the target is the ordinary Euclidean closed unit ball.
-/

namespace LiuClassification

/-- The standard n-bonacci central tile is a closed (n-1)-ball exactly at orders 2,3,4. -/
theorem liu_n_bonacci_closed_ball_iff (n : ℕ) (hn : 2 ≤ n) :
    Nonempty ((RauzyNonball.standardFixedTile n) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n-1))) 1) ↔ n ≤ 4 := by
  change IsClosedBall n ↔ n ≤ 4
  constructor
  · exact liu_ball_order_bound n
  · intro hn4
    interval_cases n
    · exact standard_two_ball
    · exact standard_three_ball
    · exact standard_four_ball

/-- An equivalent finite-list formulation of the same unconditional classification. -/
theorem liu_n_bonacci_closed_ball_iff_orders (n : ℕ) (hn : 2 ≤ n) :
    IsClosedBall n ↔ n = 2 ∨ n = 3 ∨ n = 4 := by
  rw [show IsClosedBall n ↔ n ≤ 4 from liu_n_bonacci_closed_ball_iff n hn]
  omega

#print axioms standard_two_ball
#print axioms standard_three_ball
#print axioms standard_four_ball
#print axioms liu_n_bonacci_closed_ball_iff
#print axioms liu_n_bonacci_closed_ball_iff_orders

end LiuClassification
