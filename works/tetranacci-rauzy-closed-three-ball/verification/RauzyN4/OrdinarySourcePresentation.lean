import RauzyN4.OriginalTerminalAmbientCertified

/-! A concrete free-product source for ordinary component-and-loop images.

Every component group remains an actual source factor. Each supplementary
loop gets one infinite cyclic source factor, mapped by its actual powers.
The evaluation map has exactly the ordinary generated image. Surjectivity
and injectivity on individual component factors are separate conclusions;
no injectivity of the entire free-product evaluation is asserted.
-/

noncomputable section
open Set Function

namespace RauzyN4.OrdinarySourcePresentation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} (A : ι → Type) [∀ i, Group (A i)]

def Factor (m : ℕ) : ι ⊕ Fin m → Type
  | Sum.inl i => A i
  | Sum.inr _ => Multiplicative ℤ

instance factorGroup (m : ℕ) (i : ι ⊕ Fin m) : Group (Factor A m i) := by
  cases i with
  | inl i => exact inferInstanceAs (Group (A i))
  | inr j => exact inferInstanceAs (Group (Multiplicative ℤ))

abbrev Source (m : ℕ) := Monoid.CoprodI (Factor A m)

def componentOf (m : ℕ) (i : ι) : A i →* Source A m :=
  Monoid.CoprodI.of (M := Factor A m) (i := Sum.inl i)

def cyclicOf (m : ℕ) (j : Fin m) : Multiplicative ℤ →* Source A m :=
  Monoid.CoprodI.of (M := Factor A m) (i := Sum.inr j)

def loopGenerator (m : ℕ) (j : Fin m) : Source A m :=
  cyclicOf A m j (Multiplicative.ofAdd (1 : ℤ))

variable {H : Type} [Group H]

def cyclicMap (g : H) : Multiplicative ℤ →* H where
  toFun n := g ^ Multiplicative.toAdd n
  map_one' := by change g ^ (0 : ℤ) = 1; exact zpow_zero g
  map_mul' a b := by
    change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) =
      g ^ Multiplicative.toAdd a * g ^ Multiplicative.toAdd b
    exact zpow_add g _ _

def factorMap {m : ℕ} (f : ∀ i, A i →* H) (ell : Fin m → H) :
    ∀ i, Factor A m i →* H
  | Sum.inl i => f i
  | Sum.inr j => cyclicMap (ell j)

def evaluation {m : ℕ} (f : ∀ i, A i →* H) (ell : Fin m → H) :
    Source A m →* H := Monoid.CoprodI.lift (factorMap A f ell)

@[simp] theorem evaluation_component {m : ℕ}
    (f : ∀ i, A i →* H) (ell : Fin m → H) (i : ι) (x : A i) :
    evaluation A f ell (componentOf A m i x) = f i x := by
  rfl

@[simp] theorem evaluation_loop {m : ℕ}
    (f : ∀ i, A i →* H) (ell : Fin m → H) (j : Fin m) :
    evaluation A f ell (loopGenerator A m j) = ell j := by
  change (ell j) ^ (1 : ℤ) = ell j
  exact zpow_one _

def generators {m : ℕ} (f : ∀ i, A i →* H) (ell : Fin m → H) : Set H :=
  {g | ∃ i x, f i x = g} ∪ Set.range ell

/-- The actual evaluation has exactly the ordinary generated image. -/
theorem evaluation_range {m : ℕ}
    (f : ∀ i, A i →* H) (ell : Fin m → H) :
    (evaluation A f ell).range = Subgroup.closure (generators A f ell) := by
  let P : Subgroup H := Subgroup.closure (generators A f ell)
  apply le_antisymm
  · rintro h ⟨w, rfl⟩
    induction w using Monoid.CoprodI.induction_on with
    | one => simpa using P.one_mem
    | of j x =>
      cases j with
      | inl i =>
        change f i x ∈ P
        exact Subgroup.subset_closure (Or.inl ⟨i, x, rfl⟩)
      | inr j =>
        change (ell j) ^ (Multiplicative.toAdd (x : Multiplicative ℤ) : ℤ) ∈ P
        exact P.zpow_mem (Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)) _
    | mul x y hx hy => simpa only [map_mul] using P.mul_mem hx hy
  · apply (Subgroup.closure_le _).mpr
    rintro h (⟨i, x, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨componentOf A m i x, evaluation_component A f ell i x⟩
    · exact ⟨loopGenerator A m j, evaluation_loop A f ell j⟩

theorem evaluation_surjective {m : ℕ}
    (f : ∀ i, A i →* H) (ell : Fin m → H)
    (hgen : Subgroup.closure (generators A f ell) = ⊤) :
    Function.Surjective (evaluation A f ell) := by
  intro h
  have hh : h ∈ (evaluation A f ell).range := by
    rw [evaluation_range, hgen]
    trivial
  exact hh

/-- Faithfulness is proved on the literal component inclusion composite. -/
theorem component_evaluation_injective {m : ℕ}
    (f : ∀ i, A i →* H) (ell : Fin m → H) (i : ι)
    (hf : Function.Injective (f i)) :
    Function.Injective ((evaluation A f ell).comp (componentOf A m i)) := by
  intro x y h
  apply hf
  simpa only [MonoidHom.comp_apply, evaluation_component] using h

/-- Any target subgroup contains the whole image exactly when it contains
each actual component image and each actual supplementary loop. -/
theorem evaluation_range_le_iff {m : ℕ}
    (f : ∀ i, A i →* H) (ell : Fin m → H) (K : Subgroup H) :
    (evaluation A f ell).range ≤ K ↔
      (∀ i x, f i x ∈ K) ∧ (∀ j, ell j ∈ K) := by
  rw [evaluation_range, Subgroup.closure_le]
  constructor
  · intro h
    exact ⟨fun i x => h (Or.inl ⟨i, x, rfl⟩),
      fun j => h (Or.inr ⟨j, rfl⟩)⟩
  · rintro ⟨hf, he⟩ h (⟨i, x, rfl⟩ | ⟨j, rfl⟩)
    · exact hf i x
    · exact he j

end RauzyN4.OrdinarySourcePresentation
