import LiuLiuMath.CRC.Completion
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Translation algebra on a finitely generated lattice

The ring, augmentation, first moment and substitution on exponents are canonical.
-/

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.CRC
open AddMonoidAlgebra
variable {L : Type*} [AddCommGroup L]

abbrev Laurent (L : Type*) [AddCommGroup L] := AddMonoidAlgebra ℤ L

def X (v : L) : Laurent L := of ℤ L (Multiplicative.ofAdd v)

@[simp] lemma X_zero : X (0 : L) = 1 := map_one (of ℤ L)
lemma X_add (v w : L) : X (v+w) = X v * X w :=
  map_mul (of ℤ L) (Multiplicative.ofAdd v) (Multiplicative.ofAdd w)

lemma X_injective : Function.Injective (X (L := L)) :=
  fun _ _ h => congrArg Multiplicative.toAdd (of_injective (R := ℤ) (M := L) h)

def aug (L : Type*) [AddCommGroup L] : Laurent L →+* ℤ :=
  (lift ℤ ℤ L 1).toRingHom

@[simp] lemma aug_X (v : L) : aug L (X v) = 1 := by
  change lift ℤ ℤ L 1 (single v 1) = 1
  rw [lift_single]
  simp

abbrev augmentation (L : Type*) [AddCommGroup L] := RingHom.ker (aug L)

def push (p : L →+ L) : Laurent L →+* Laurent L := mapDomainRingHom ℤ p

@[simp] lemma push_X (p : L →+ L) (v : L) : push p (X v) = X (p v) := by
  change mapDomainRingHom ℤ p (single v 1) = single (p v) 1
  rw [mapDomainRingHom_apply, mapDomain_single]

@[elab_as_elim] lemma laurent_induction {P : Laurent L → Prop} (a : Laurent L)
    (monomial : ∀ v, P (X v)) (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (k : ℤ) a, P a → P (k • a)) : P a :=
  AddMonoidAlgebra.induction_on a monomial add smul

@[simp] lemma aug_push (p : L →+ L) (a : Laurent L) : aug L (push p a) = aug L a := by
  induction a using laurent_induction with
  | monomial v => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul n a ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]

lemma push_comp (p r : L →+ L) (a : Laurent L) :
    push (p.comp r) a = push p (push r a) := by
  induction a using laurent_induction <;> simp_all only [map_add, map_zsmul, push_X,
    AddMonoidHom.comp_apply]

lemma push_id (a : Laurent L) : push (AddMonoidHom.id L) a = a := by
  induction a using laurent_induction <;> simp_all only [map_add, map_zsmul, push_X,
    AddMonoidHom.id_apply]

lemma push_zero (a : Laurent L) : push (0 : L →+ L) a = (aug L a : Laurent L) := by
  induction a using laurent_induction with
  | monomial v => simp
  | add a b ha hb => rw [map_add, map_add, Int.cast_add, ha, hb]
  | smul n a ha => rw [map_zsmul, map_zsmul, ha, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_id]

lemma laurent_noetherian (L : Type*) [AddCommGroup L] [Module.Finite ℤ L] :
    IsNoetherianRing (Laurent L) := by
  have : Algebra.FiniteType ℤ (Laurent L) :=
    finiteType_iff_group_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  exact Algebra.FiniteType.isNoetherianRing ℤ (Laurent L)

def moment (L : Type*) [AddCommGroup L] : Laurent L →+ L :=
  (Finsupp.lift L ℤ L (fun v => -v)).toAddMonoidHom.comp coeffAddEquiv.toAddMonoidHom

@[simp] lemma moment_X (v : L) : moment L (X v) = -v := by
  change Finsupp.lift L ℤ L (fun v => -v) (Finsupp.single v 1) = -v
  simp [Finsupp.lift_apply]

lemma moment_mul (a b : Laurent L) :
    moment L (a*b) = aug L a • moment L b + aug L b • moment L a := by
  induction a using laurent_induction with
  | monomial v =>
    induction b using laurent_induction with
    | monomial w => rw [← X_add]; simp [add_comm]
    | add x y hx hy =>
      rw [mul_add, map_add, map_add, map_add, smul_add, add_smul, hx, hy, add_add_add_comm]
    | smul n b hb =>
      rw [mul_smul_comm, map_zsmul, map_zsmul, map_zsmul, hb, smul_add, smul_comm n (aug L (X v)),
        smul_assoc]
  | add x y hx hy =>
    rw [add_mul, map_add, map_add, map_add, add_smul, smul_add, hx, hy, add_add_add_comm]
  | smul n a ha =>
    rw [smul_mul_assoc, map_zsmul, map_zsmul, map_zsmul, ha, smul_add,
      smul_comm n (aug L b), smul_assoc]

lemma aug_span {A : Type*} (ℓ : A → L) (h : AddSubgroup.closure (Set.range ℓ) = ⊤) :
    Ideal.span (Set.range (fun i => 1 - X (ℓ i))) = augmentation L := by
  let J : Ideal (Laurent L) := Ideal.span (Set.range (fun i => 1 - X (ℓ i)))
  have hv (v : L) : 1 - X v ∈ J := by
    have ht : v ∈ AddSubgroup.closure (Set.range ℓ) := h.symm ▸ AddSubgroup.mem_top _
    induction ht using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Ideal.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [X_add, show 1 - X x * X y = (1-X x) + X x * (1-X y) by ring]
      exact J.add_mem hx (J.mul_mem_left _ hy)
    | neg x _ hx =>
      have hn := J.mul_mem_left (X (-x)) hx
      rw [mul_sub, mul_one, ← X_add, neg_add_cancel, X_zero] at hn
      simpa only [neg_sub] using J.neg_mem hn
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change aug L (1-X (ℓ i)) = 0
    simp
  · intro a ha
    have hx (x : Laurent L) : (aug L x : Laurent L) - x ∈ J := by
      induction x using laurent_induction with
      | monomial v => simpa only [aug_X, Int.cast_one] using hv v
      | add x y hx hy =>
        rw [map_add, Int.cast_add, add_sub_add_comm]
        exact J.add_mem hx hy
      | smul n x hx =>
        rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_id, ← zsmul_eq_mul, ← smul_sub]
        rw [← Int.cast_smul_eq_zsmul (Laurent L)]
        exact J.smul_mem _ hx
    change aug L a = 0 at ha
    have ht := hx a
    rw [ha, Int.cast_zero, zero_sub, neg_mem_iff] at ht
    exact ht

end LiuLiuMath.CRC
