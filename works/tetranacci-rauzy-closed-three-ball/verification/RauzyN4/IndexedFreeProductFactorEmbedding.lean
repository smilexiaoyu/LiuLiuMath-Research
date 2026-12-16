import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic

/-! A selected factor of an indexed free product is made the literal left
factor of a binary free product.  A fold homomorphism proves that the new
map is injective.  Keeping a duplicate copy of the full indexed product on
the right avoids dependent reindexing of the complementary family. -/

noncomputable section
open Set Function
namespace RauzyN4.IndexedFreeProductFactorEmbedding
set_option autoImplicit false
set_option Elab.async false

universe u v w
variable {I : Type u} (F : I → Type v) [∀ i, Group (F i)] (i₀ : I)

def generator (i : I) : F i →* Monoid.Coprod (F i₀) (Monoid.CoprodI F) := by
  classical
  by_cases hi : i = i₀
  · subst i
    exact Monoid.Coprod.inl
  · exact Monoid.Coprod.inr.comp (Monoid.CoprodI.of (i := i))

def isolate : Monoid.CoprodI F →* Monoid.Coprod (F i₀) (Monoid.CoprodI F) :=
  Monoid.CoprodI.lift (generator F i₀)

def fold : Monoid.Coprod (F i₀) (Monoid.CoprodI F) →* Monoid.CoprodI F :=
  Monoid.Coprod.lift (Monoid.CoprodI.of (i := i₀)) (MonoidHom.id _)

@[simp] theorem isolate_selected (x : F i₀) :
    isolate F i₀ (Monoid.CoprodI.of (i := i₀) x) = Monoid.Coprod.inl x := by
  simp [isolate, generator]

theorem fold_isolate : (fold F i₀).comp (isolate F i₀) = MonoidHom.id _ := by
  classical
  apply Monoid.CoprodI.ext_hom
  intro i
  by_cases hi : i = i₀
  · subst i
    ext x
    simp [fold, isolate, generator]
  · ext x
    simp [fold, isolate, generator, hi]

theorem isolate_injective : Injective (isolate F i₀) :=
  (show LeftInverse (fold F i₀) (isolate F i₀) from
    fun x => DFunLike.congr_fun (fold_isolate F i₀) x).injective

theorem map_left_equiv_injective {A : Type u} {B : Type v} {R : Type w}
    [Group A] [Group B] [Group R] (e : A ≃* B) :
    Injective (Monoid.Coprod.map e.toMonoidHom (MonoidHom.id R)) := by
  have h : (Monoid.Coprod.map e.symm.toMonoidHom (MonoidHom.id R)).comp
      (Monoid.Coprod.map e.toMonoidHom (MonoidHom.id R)) = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext <;> ext x <;> simp
  exact (show LeftInverse
    (Monoid.Coprod.map e.symm.toMonoidHom (MonoidHom.id R))
    (Monoid.Coprod.map e.toMonoidHom (MonoidHom.id R)) from
      fun x => DFunLike.congr_fun h x).injective

end RauzyN4.IndexedFreeProductFactorEmbedding
