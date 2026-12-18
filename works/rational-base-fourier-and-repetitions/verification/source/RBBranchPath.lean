import RBFiniteBranch
import RBActualPaths
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq

namespace RationalBase.Base

def DigitPath (b : Base) : Nat → Type
  | 0 => PUnit
  | d+1 => Fin b.p × DigitPath b d

def pathNumerator (b : Base) : (d : Nat) → b.DigitPath d → Nat
  | 0, _ => 0
  | d+1, m => b.q^d*m.1.val+b.p*pathNumerator b d m.2

noncomputable def branchPath (b : Base) (hc : Nat.Coprime b.p b.q) :
    (a d : Nat) → b.Residues a → b.DigitPath d → b.Residues (a+d)
  | a, 0, x, _ => x
  | a, d+1, x, w =>
    let z := branchPath b hc (a+1) d (b.nextBranch hc a x w.1) w.2
    ⟨z.val, by
      rw [show a+(d+1)=(a+1)+d by omega]
      exact z.isLt⟩

theorem branchPath_compatible (b : Base) (hc : Nat.Coprime b.p b.q) (a d : Nat)
    (x : b.Residues a) (w : b.DigitPath d) :
    (b.q:Int)^(a+d) ∣ (b.q:Int)^d*(x.val:Int)-(b.pathNumerator d w:Int)-
       (b.p:Int)^d*((b.branchPath hc a d x w).val:Int) := by
  induction d generalizing a with
  | zero =>
    simp [branchPath,pathNumerator]
  | succ d ih =>
    let y := b.nextBranch hc a x w.1
    let z := b.branchPath hc (a+1) d y w.2
    have first := (b.nextBranch_eq_iff hc a x w.1 y).mp rfl
    have tail := ih (a+1) y w.2
    obtain ⟨c,hc'⟩ := first
    obtain ⟨e,he⟩ := tail
    change (b.q:Int)^(a+(d+1)) ∣ (b.q:Int)^(d+1)*(x.val:Int)-
        ((b.q^d*w.1.val+b.p*b.pathNumerator d w.2:Nat):Int)-
        (b.p:Int)^(d+1)*(z.val:Int)
    push_cast
    refine ⟨c+(b.p:Int)*e,?_⟩
    calc
      _ = (b.q:Int)^d*((b.q:Int)*(x.val:Int)-(w.1.val:Int)-(b.p:Int)*(y.val:Int)) +
         (b.p:Int)*((b.q:Int)^d*(y.val:Int)-(b.pathNumerator d w.2:Int)-
              (b.p:Int)^d*(z.val:Int)) := by rw [pow_succ,pow_succ]; ring
      _ = _ := by
        change (b.q:Int)*↑x.val-↑w.1.val-(b.p:Int)*↑y.val = (b.q:Int)^(a+1)*c at hc'
        change (b.q:Int)^d*↑y.val-↑(b.pathNumerator d w.2)-(b.p:Int)^d*↑z.val =
          (b.q:Int)^((a+1)+d)*e at he
        rw [hc',he,←mul_assoc,←pow_add,
          show d+(a+1)=a+(d+1) by omega, show (a+1)+d=a+(d+1) by omega]
        ring

def actualDigitPath (b : Base) : (d : Nat) → Nat → b.DigitPath d
  | 0, _ => PUnit.unit
  | d+1, n => (⟨b.digit n,b.digit_lt n⟩,actualDigitPath b d (b.quotient n))

theorem actualDigitPath_numerator (b : Base) (d n : Nat) :
    b.pathNumerator d (b.actualDigitPath d n)=b.prefixNumerator d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [actualDigitPath,pathNumerator,prefixNumerator,ih]

theorem actualPath_compatible (b : Base) (hc : Nat.Coprime b.p b.q)
    (a d n : Nat) (x : b.Residues a) :
    (b.q:Int)^(a+d) ∣
      b.affineNumerator d n x.val-(b.p:Int)^d*
        ((b.branchPath hc a d x (b.actualDigitPath d n)).val:Int) := by
  have hx := b.branchPath_compatible hc a d x (b.actualDigitPath d n)
  rw [b.actualDigitPath_numerator] at hx
  exact hx


private theorem equal_residues_of_scaled_mod (b : Base) (hc : Nat.Coprime b.p b.q)
    (a D : Nat) (z z' : b.Residues (a+D)) 
    (h : (b.q:Int)^(a+D) ∣ (b.p:Int)^D*((z'.val:Int)-(z.val:Int))) : z=z' := by
  have hh : ((b.p^D*z.val:Nat):Int) ≡ ((b.p^D*z'.val:Nat):Int) [ZMOD ((b.q^(a+D):Nat):Int)] := by
    apply Int.modEq_iff_dvd.mpr
    push_cast
    rw [← mul_sub]
    exact h
  have hNat := Int.natCast_modEq_iff.mp hh
  have hp : Nat.gcd (b.q^(a+D)) (b.p^D)=1 := (hc.pow D (a+D)).symm
  have hz := Nat.ModEq.cancel_left_of_coprime hp hNat
  change z.val%(b.q^(a+D))=z'.val%(b.q^(a+D)) at hz
  rw [Nat.mod_eq_of_lt z.isLt,Nat.mod_eq_of_lt z'.isLt] at hz
  exact Fin.ext hz

/-- Actual completed integer paths have identical finite outputs under the
source translation. No q-adic completion or limiting path is required. -/
theorem terminal_paths_same_residue (b : Base) (hc : Nat.Coprime b.p b.q)
    (a D v k : Nat) {x x' : b.Residues a}
    (hx : (b.q:Int)^a ∣ (x'.val:Int)-(x.val:Int)-(k:Int))
    (hv : b.parent D v=0) (hw : b.parent D (v+k)=0) :
    b.branchPath hc a D x (b.actualDigitPath D v) =
      b.branchPath hc a D x' (b.actualDigitPath D (v+k)) := by
  let z := b.branchPath hc a D x (b.actualDigitPath D v)
  let z' := b.branchPath hc a D x' (b.actualDigitPath D (v+k))
  obtain ⟨j,hj⟩ := hx
  obtain ⟨r,hr⟩ := b.actualPath_compatible hc a D v x
  obtain ⟨s,hs⟩ := b.actualPath_compatible hc a D (v+k) x'
  have he := b.actual_integer_paths_coalesce D v k hv hw x.val
  have hh : (x'.val:Int)=(x.val:Int)+(k:Int)+(b.q:Int)^a*j := by omega
  have hnum : b.affineNumerator D (v+k) x'.val =
      b.affineNumerator D v x.val+(b.q:Int)^(a+D)*j := by
    rw [he]
    unfold affineNumerator
    rw [hh,pow_add]
    ring
  change b.affineNumerator D v x.val-(b.p:Int)^D*(z.val:Int)=(b.q:Int)^(a+D)*r at hr
  change b.affineNumerator D (v+k) x'.val-(b.p:Int)^D*(z'.val:Int)=(b.q:Int)^(a+D)*s at hs
  change z=z'
  apply b.equal_residues_of_scaled_mod hc a D
  refine ⟨j+r-s,?_⟩
  rw [hnum] at hs
  rw [mul_sub,mul_sub,mul_add]
  omega

#print axioms terminal_paths_same_residue

#print axioms branchPath_compatible
#print axioms actualPath_compatible
end RationalBase.Base

