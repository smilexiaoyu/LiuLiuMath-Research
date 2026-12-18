import RBStoppingDifferences
import RBPathExpansion
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

namespace RationalBase.Base

def pathFinList (b : Base) : (d : Nat) → b.DigitPath d → List (Fin b.p)
  | 0,_ => []
  | d+1,w => w.1 :: pathFinList b d w.2

def zeroPath (b : Base) : (d : Nat) → b.DigitPath d
  | 0 => PUnit.unit
  | d+1 => (b.zeroDigit,zeroPath b d)

theorem zeroPath_list (b : Base) (d : Nat) :
    b.pathFinList d (b.zeroPath d)=List.replicate d b.zeroDigit := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [zeroPath,pathFinList,List.replicate_succ,ih]

def stoppingBlocks (b : Base) (k H m D : Nat) :
    (n : Nat) → (Fin n → b.DigitPath D) → JointState k H m → JointState k H m
  | 0,_,u => u
  | n+1,w,u => stoppingBlocks b k H m D n (fun i => w i.succ)
      (b.stoppingRun k H m (b.pathFinList D (w 0)) u)

theorem stoppingBlocks_frozen (b : Base) (k H m D n : Nat) (w : Fin n→b.DigitPath D)
    (u : JointState k H m) (h : jointAbsorbed u) :
    b.stoppingBlocks k H m D n w u=u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stoppingBlocks,b.stoppingRun_freeze k H m _ u h]
    exact ih _

theorem zeroBlock_forces_absorption (b : Base) (k H m n : Nat) (w : Fin n→b.DigitPath H)
    (u : JointState k H m) (j : Fin n) (hj : w j=b.zeroPath H) :
    jointAbsorbed (b.stoppingBlocks k H m H n w u) := by
  induction n generalizing u with
  | zero => exact j.elim0
  | succ n ih =>
    rw [stoppingBlocks]
    refine Fin.cases ?_ (fun i=>?_) j hj
    · intro h0
      rw [h0,b.zeroPath_list]
      have hz := b.stopping_zero_absorbs k H m u
      rw [b.stoppingBlocks_frozen k H m H n _ _ hz]
      exact hz
    · intro hi
      exact ih (fun j => w j.succ) _ i hi

theorem finite_bad_block_count (b : Base) (k H m n : Nat) (u : JointState k H m) :
    Fintype.card {w : Fin n→b.DigitPath H // ¬jointAbsorbed (b.stoppingBlocks k H m H n w u)}
      ≤ (b.p^H-1)^n := by
  classical
  let B := {i : b.DigitPath H // i≠b.zeroPath H}
  let f (w : {w : Fin n→b.DigitPath H // ¬jointAbsorbed (b.stoppingBlocks k H m H n w u)})
      (j : Fin n) : B :=
    ⟨w.val j,fun h=>w.property (b.zeroBlock_forces_absorption k H m n w.val u j h)⟩
  have inject : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun h j)
  have he := Fintype.card_le_of_injective f inject
  have hb : Fintype.card B=b.p^H-1 := by
    change Fintype.card {i : b.DigitPath H // i≠b.zeroPath H} = _
    rw [Fintype.card_subtype_compl (fun i => i=b.zeroPath H),Fintype.card_subtype_eq,b.card_digitPath]
  rw [Fintype.card_fun,Fintype.card_fin,hb] at he
  exact he

/-- Exact finite-block absorption rate before the passage from uniformly
random low-digit cuts to deterministic intervals in the true sequence. -/
theorem finite_bad_block_fraction (b : Base) (k H m n : Nat) (u : JointState k H m) :
    (Fintype.card {w : Fin n→b.DigitPath H //
       ¬jointAbsorbed (b.stoppingBlocks k H m H n w u)}:ℝ)/(b.p:ℝ)^(H*n) ≤
         (1-((b.p:ℝ)^H)⁻¹)^n := by
  have hp : (0:ℝ)<(b.p:ℝ)^H := pow_pos (Nat.cast_pos.mpr b.p_pos) _
  have hnat : 1≤b.p^H := Nat.pow_pos b.p_pos
  have hh := b.finite_bad_block_count k H m n u
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr b.p_pos) _)).mpr
  rw [pow_mul,←mul_pow]
  have e : (1-((b.p:ℝ)^H)⁻¹)*(b.p:ℝ)^H = ((b.p^H-1:Nat):ℝ) := by
    rw [sub_mul,one_mul,inv_mul_cancel₀ (ne_of_gt hp),Nat.cast_sub hnat,Nat.cast_pow,Nat.cast_one]
  rw [e]
  exact_mod_cast hh

#print axioms zeroBlock_forces_absorption
#print axioms finite_bad_block_fraction
end RationalBase.Base
