import RBWidthBalance
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators
namespace RationalBase.Base

/-- An incoming branch on the representatives x mod q^a and digit d. -/
def Incoming (b : Base) (a : Nat) (z : Int) :=
  { r : Fin (b.q^a) × Fin b.p //
    ((b.q:Int)^(a+1) ∣ (b.q:Int)*(r.1.val:Int)-(r.2.val:Int)-(b.p:Int)*z) }

noncomputable instance (b : Base) (a : Nat) (z : Int) : Fintype (b.Incoming a z) := by
  classical
  unfold Incoming
  infer_instance

private def widthCount (b : Base) (z : Int) : Nat := (b.leftCut (z+1)-b.leftCut z).toNat

private theorem widthCount_cast (b : Base) (z : Int) :
    (b.widthCount z:Int)=b.leftCut (z+1)-b.leftCut z := by
  have h := b.leftCut_strict (show z<z+1 by omega)
  unfold widthCount
  exact (Int.ofNat_toNat _).trans (max_eq_left (by omega))

private theorem q_pow_pos_int (b : Base) (a : Nat) : 0<(b.q:Int)^a := by
  apply pow_pos
  have := b.q_pos
  omega

private def parentRepresentative (b : Base) (a : Nat) (y : Int) : Fin (b.q^a) :=
  ⟨(y%(b.q:Int)^a).toNat, by
    have h := Int.emod_lt_of_pos y (b.q_pow_pos_int a)
    have hn := Int.emod_nonneg y (ne_of_gt (b.q_pow_pos_int a))
    have hc : ((y%(b.q:Int)^a).toNat:Int)=y%(b.q:Int)^a :=
      (Int.ofNat_toNat _).trans (max_eq_left hn)
    have hc' : ((b.q^a:Nat):Int)=(b.q:Int)^a := Int.natCast_pow _ _
    omega⟩

private theorem parentRepresentative_cast (b : Base) (a : Nat) (y : Int) :
    ((b.parentRepresentative a y).val:Int)=y%(b.q:Int)^a :=
  (Int.ofNat_toNat _).trans (max_eq_left (Int.emod_nonneg y (ne_of_gt (b.q_pow_pos_int a))))

private def signedDigitRepresentative (b : Base) (y : Int) : Fin b.p :=
  ⟨(b.signedDigit y).toNat, by
    have hn := b.signedDigit_bounds y
    have hc : ((b.signedDigit y).toNat:Int)=b.signedDigit y :=
      (Int.ofNat_toNat _).trans (max_eq_left hn.1)
    omega⟩

private theorem signedDigitRepresentative_cast (b : Base) (y : Int) :
    ((b.signedDigitRepresentative y).val:Int)=b.signedDigit y :=
  (Int.ofNat_toNat _).trans (max_eq_left (b.signedDigit_bounds y).1)

private theorem incoming_residue_of_int (b : Base) (a : Nat) (y : Int) :
    ((b.q:Int)^a ∣ ((b.parentRepresentative a y).val:Int)-y) := by
  rw [b.parentRepresentative_cast]
  refine ⟨-(y/(b.q:Int)^a),?_⟩
  rw [Int.mul_neg]
  have he := Int.emod_add_mul_ediv y ((b.q:Int)^a)
  omega

private theorem representative_eq_of_dvd (b : Base) (a : Nat) (y : Int) (x : Fin (b.q^a))
    (hx : ((b.q:Int)^a ∣ (x.val:Int)-y)) : b.parentRepresentative a y=x := by
  apply Fin.ext
  have hl : (x.val:Int)<(b.q:Int)^a := by exact_mod_cast x.isLt
  have he : ((b.parentRepresentative a y).val:Int)=(x.val:Int) := by
    rw [b.parentRepresentative_cast]
    obtain ⟨t,ht⟩ := hx
    have hy : y=(x.val:Int)+(b.q:Int)^a*(-t) := by rw [Int.mul_neg]; omega
    rw [hy,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) hl]
  exact Int.ofNat.inj he

private def ofFirstLevelInterval (b : Base) (a : Nat) (z : Int) (j : Fin (b.widthCount z)) :
    b.Incoming a z := by
  let y := b.leftCut z+(j.val:Int)
  let x := b.parentRepresentative a y
  let d := b.signedDigitRepresentative y
  have hy : b.leftCut z ≤ y := by dsimp [y]; omega
  have hwy := b.widthCount_cast z
  have hi := j.isLt
  have hy' : y<b.leftCut (z+1) := by dsimp [y]; omega
  refine ⟨(x,d),?_⟩
  change ((b.q:Int)^(a+1) ∣ (b.q:Int)*(x.val:Int)-(d.val:Int)-(b.p:Int)*z)
  rw [b.signedDigitRepresentative_cast]
  exact (b.branch_is_true_inverse a (x.val:Int) z (b.signedDigit y)
    (b.signedDigit_bounds y).1 (b.signedDigit_bounds y).2).mpr
      ⟨y,hy,hy',rfl,b.incoming_residue_of_int a y⟩

private theorem ofFirstLevelInterval_injective (b : Base) (a : Nat) (z : Int) :
    Function.Injective (b.ofFirstLevelInterval a z) := by
  intro i j h
  have dc := congrArg (fun r : b.Incoming a z => (r.val.2.val:Int)) h
  change ((b.signedDigitRepresentative (b.leftCut z+(i.val:Int))).val:Int)=
    ((b.signedDigitRepresentative (b.leftCut z+(j.val:Int))).val:Int) at dc
  rw [b.signedDigitRepresentative_cast,b.signedDigitRepresentative_cast] at dc
  have quotient_of_interval (l : Fin (b.widthCount z)) :
      b.quotientZ (b.leftCut z+(l.val:Int))=z := by
    have hc := b.widthCount_cast z
    have hl := l.isLt
    have h1 : b.leftCut z≤b.leftCut z+(l.val:Int) := by omega
    have h2 : b.leftCut z+(l.val:Int)<b.leftCut (z+1) := by omega
    exact (b.parentZ_fiber 1 _ z).mpr ⟨h1,h2⟩
  have h1 := b.signed_euclidean (b.leftCut z+(i.val:Int))
  have h2 := b.signed_euclidean (b.leftCut z+(j.val:Int))
  rw [quotient_of_interval] at h1 h2
  have he : (b.q:Int)*(b.leftCut z+(i.val:Int)) =
      (b.q:Int)*(b.leftCut z+(j.val:Int)) := by omega
  have hq : (b.q:Int)≠0 := by have := b.q_pos; omega
  have eq := mul_left_cancel₀ hq he
  exact Fin.ext (by omega)

private theorem ofFirstLevelInterval_surjective (b : Base) (a : Nat) (z : Int) :
    Function.Surjective (b.ofFirstLevelInterval a z) := by
  rintro ⟨⟨x,d⟩,h⟩
  have hd : (d.val:Int)<(b.p:Int) := by exact_mod_cast d.isLt
  obtain ⟨y,hy,hy',hdy,hx⟩ := (b.branch_is_true_inverse a (x.val:Int) z (d.val:Int)
    (by omega) hd).mp h
  have hJC : ((y-b.leftCut z).toNat:Int)=y-b.leftCut z :=
    (Int.ofNat_toNat _).trans (max_eq_left (by omega))
  have hw := b.widthCount_cast z
  let j : Fin (b.widthCount z) := ⟨(y-b.leftCut z).toNat,by omega⟩
  have hJ : b.leftCut z+(j.val:Int)=y := by dsimp [j]; omega
  refine ⟨j,?_⟩
  apply Subtype.ext
  change (b.parentRepresentative a (b.leftCut z+(j.val:Int)),
          b.signedDigitRepresentative (b.leftCut z+(j.val:Int)))=(x,d)
  rw [hJ,b.representative_eq_of_dvd a y x hx]
  congr 1
  apply Fin.ext
  exact Int.ofNat.inj ((b.signedDigitRepresentative_cast y).trans hdy)

private theorem representative_width (b : Base) (a : Nat) (y : Int) :
    b.inverseWidth a ((b.parentRepresentative a y).val:Int)=b.inverseWidth a y := by
  rw [b.parentRepresentative_cast]
  have h := Int.emod_add_mul_ediv y ((b.q:Int)^a)
  have he : y%(b.q:Int)^a=y+(b.q:Int)^a*(-(y/(b.q:Int)^a)) := by
    rw [Int.mul_neg]
    omega
  rw [he,b.inverseWidth_period]

/-- Exact finite branch balance, in atom numerators. This gives unweighted
stationarity after the source width is divided by p^a and digit weight by p. -/
theorem stationary_integer_branch_weights (b : Base) (a : Nat) (z : Int) :
    ∑ r : b.Incoming a z,b.inverseWidth a (r.val.1.val:Int)=b.inverseWidth (a+1) z := by
  classical
  let e : Fin (b.widthCount z) ≃ b.Incoming a z := Equiv.ofBijective
    (b.ofFirstLevelInterval a z) ⟨b.ofFirstLevelInterval_injective a z,
       b.ofFirstLevelInterval_surjective a z⟩
  calc
    _ = ∑ j : Fin (b.widthCount z), b.inverseWidth a (b.leftCut z+(j.val:Int)) := by
      symm
      apply Fintype.sum_equiv e
      intro j
      exact (b.representative_width a (b.leftCut z+(j.val:Int))).symm
    _ = _ := by
      exact (Fin.sum_univ_eq_sum_range
        (fun j : Nat => b.inverseWidth a (b.leftCut z+(j:Int))) (b.widthCount z)).trans
          (b.true_width_balance a z)

#print axioms stationary_integer_branch_weights
end RationalBase.Base

