import RBDigitKernel
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card

namespace RationalBase.Base

def progressionCount (b : Base) (H m A y X L : Nat) : Nat :=
  ((Finset.range L).filter (fun i => (X+i)%H=A%H ∧ b.digitSum (X+i)%m=y%m)).card

def progressionObstruction (b : Base) (H m : Nat) : Nat :=
  Nat.gcd H (Nat.gcd m (b.p-b.q))

theorem progression_residue_necessary (b : Base) (H m A y n : Nat)
    (hn : n%H=A%H) (hs : b.digitSum n%m=y%m) :
    y%(b.progressionObstruction H m)=(b.q*A)%(b.progressionObstruction H m) := by
  let g := b.progressionObstruction H m
  have hH : g ∣ H := Nat.gcd_dvd_left _ _
  have hm : g ∣ m := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hq : g ∣ b.p-b.q := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have c1 : n ≡ A [MOD g] := (show n ≡ A [MOD H] from hn).of_dvd hH
  have c2 : b.digitSum n ≡ y [MOD g] := (show b.digitSum n ≡ y [MOD m] from hs).of_dvd hm
  have c3 : b.digitSum n ≡ b.q*n [MOD g] :=
    (show b.digitSum n ≡ b.q*n [MOD b.p-b.q] from b.digitSum_congruence n).of_dvd hq
  exact c2.symm.trans (c3.trans (c1.mul_left b.q))

theorem progression_incompatible_count_zero (b : Base) (H m A y X L : Nat)
    (hh : y%(b.progressionObstruction H m) ≠ (b.q*A)%(b.progressionObstruction H m)) :
    b.progressionCount H m A y X L=0 := by
  unfold progressionCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have hp := (Finset.mem_filter.mp hn).2
  exact hh (b.progression_residue_necessary H m A y (X+n) hp.1 hp.2)

#print axioms progression_incompatible_count_zero
end RationalBase.Base
