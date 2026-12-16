import RauzyN4.R148QZCapOpenCover
import RauzyN4.R148QZCompactSupportVanishing

/-! The empty member of the actual open-cover cap argument. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace RauzyN4.R148QZCapEmpty
open R148QZReducedH0 R148QZCompactSupport R148QZCompactSupportCap
open R148QZCapOpenCover R148QZCompactSupportVanishing
set_option autoImplicit false
set_option Elab.async false

theorem qzHomology_isZero_of_isEmpty (X : TopCat.{0}) [IsEmpty X] (n : ℕ) :
    IsZero (R148QZReducedH0.homology X n) := by
  cases n with
  | zero => exact homologyZero_isZero_of_isEmpty X
  | succ n =>
    exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (n + 1) coefficients X (Nat.succ_ne_zero n)

theorem cap_bijective_of_isEmpty (X : TopCat.{0}) [T2Space X] [IsEmpty X]
    (k m : ℕ) (c : CompatibleIntegerFamily X (k + m)) :
    Function.Bijective (compactSupportCap X k m c) := by
  letI : Subsingleton (CompactCohomology X k) := compactSupport_subsingleton_of_isEmpty k
  letI : Subsingleton (R148QZReducedH0.homology X m) :=
    ModuleCat.subsingleton_of_isZero (qzHomology_isZero_of_isEmpty X m)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

theorem capProperty_empty (X : TopCat.{0}) [T2Space X] (n : ℕ) :
    CapProperty X n ∅ := by
  intro k m _ c _
  exact cap_bijective_of_isEmpty (TopCat.of (∅ : Set X)) k m c

end RauzyN4.R148QZCapEmpty
