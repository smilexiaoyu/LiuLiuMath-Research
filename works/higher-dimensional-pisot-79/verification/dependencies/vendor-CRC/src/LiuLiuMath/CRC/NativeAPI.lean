import LiuLiuMath.CRC.NineMEFLift

/-! # Word hypotheses shared by the marker, cohomology and extension arguments -/
set_option autoImplicit false
namespace LiuLiuMath.CRC.Nine
variable {A T V : Type*}

structure Marker (σ : A → List A) (q : ℕ) where
  big : 4 ≤ q
  len : ∀ a, (σ a).length = q
  pos : Positive σ
  inj : Function.Injective σ
  mark : A → Bool
  first : ∀ a, ((σ a).map mark).take 2 = [true,true]
  last : ∀ a, ((σ a).map mark).getLast? = some true
  only : ∀ a (u v : List Bool), ((σ a).map mark).drop 1 ≠ u ++ true :: true :: v

structure Edges [DecidableEq A] (σ : A → List A) (q : ℕ) (V : Type*) where
  data : Marker σ q
  src : A → V
  dst : A → V
  loop : V → A
  start : ∀ b, ∃ w, σ b = loop (src b) :: w
  stop : ∀ b, ∃ w, σ b = w ++ [loop (dst b)]
  path : ∀ (x : X σ) (j : ℤ), src (x.val (j+1)) = dst (x.val j)
  u : A → ℕ
  h : V → A → ℕ
  square : ∀ a b, ((σ a).flatMap σ).count b + h (src a) b =
    u b + h (dst a) b

structure CoverRules [DecidableEq T] [DecidableEq V] (σ : T → List T) (φ : T × V → List (T × V)) (q : ℕ) where
  base : Marker σ q
  lifted : Edges φ q V
  z : T
  P : T → Equiv.Perm V
  rule : ∀ b, (φ b).map Prod.fst = σ b.1
  start : ∀ b, ∃ w, φ b = (z,b.2) :: w
  path : ∀ (x : X φ) j, (x.val (j+1)).2 = P (x.val j).1 (x.val j).2
  rep : Repeat φ

end LiuLiuMath.CRC.Nine
