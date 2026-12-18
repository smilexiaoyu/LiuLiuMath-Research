import RBCommonBank
import RBDistinctPath
import RBPathVariance
import RBShiftOverlap

namespace RationalBase.Base

noncomputable def twistedDigitPhase (b : Base) (ω : UnitPhase)
    (χ : ℚ →+ Additive UnitPhase) (a : Nat) (j : Fin b.p) :=
  phaseValue (b.digitFactor ω χ a j)

theorem twistedDigitPhase_unit (b : Base) (ω : UnitPhase)
    (χ : ℚ →+ Additive UnitPhase) (a : Nat) (j : Fin b.p) :
    Complex.normSq (b.twistedDigitPhase ω χ a j)=1 :=
  phaseValue_normSq_one _

theorem twistedPathPhase (b : Base) (ω : UnitPhase)
    (χ : ℚ →+ Additive UnitPhase) (a d : Nat) (w : b.DigitPath d) :
    b.complexPathPhase (b.twistedDigitPhase ω χ) a d w =
      phaseValue (b.pathFactor ω χ a d w) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [complexPathPhase,pathFactor,ih]
    change phaseValueHom _*phaseValueHom _=phaseValueHom (_*_)
    rw [map_mul]

theorem terminal_twist_comparison (b : Base) (hc : Nat.Coprime b.p b.q)
    (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase) (a D v k : Nat)
    (hl : b.parent D v=0) (hr : b.parent D (v+k)=0) (F : b.Residues (a+D)→ℂ)
    (x : b.Residues a) :
    b.pathSample hc (b.twistedDigitPhase ω χ) a D F
      (b.actualDigitPath D (v+k)) (b.residueShift a k x) =
      phaseValue (ω^(actualIncrement b k v)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(k:ℚ))).toMul)*
      b.pathSample hc (b.twistedDigitPhase ω χ) a D F (b.actualDigitPath D v) x := by
  unfold pathSample
  rw [b.twistedPathPhase,b.twistedPathPhase,
    ← b.terminal_paths_same_residue hc a D v k (b.residueShift_congruence a k x) hl hr,
    ← b.actual_terminal_ratio ω χ a D v k hl hr]
  change phaseValueHom _ * _ = phaseValueHom _ * (phaseValueHom _ * _)
  rw [← mul_assoc, ← map_mul, div_mul_cancel]

private theorem phase_cancel {G : Type*} [CommGroup G] (u v z : G) :
    (u*z)/(v*z)=u/v := by
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (u*v⁻¹)*(z*z⁻¹) := by ac_rfl
    _ = _ := by simp

theorem twist_gap_exact (b : Base) (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase)
    (a k v : Nat) :
    Complex.normSq
      (phaseValue (ω^(actualIncrement b k v)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(k:ℚ))).toMul)-
       phaseValue (ω^(actualIncrement b k 0)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(k:ℚ))).toMul)) =
      phaseLength (ω^(actualDifference b k v))^2 := by
  rw [phaseValue_distance_sq,phase_cancel,actualDifference,zpow_sub,div_eq_mul_inv]


#print axioms terminal_twist_comparison
#print axioms twist_gap_exact
end RationalBase.Base
