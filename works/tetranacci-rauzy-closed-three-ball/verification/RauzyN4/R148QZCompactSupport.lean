import RauzyN4.R148QZRelativeCohomology
import Mathlib.Topology.Sets.Compacts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Filtered.Basic

/-! Compactly supported Q/Z cohomology from the actual relative singular
cochain complexes.  The index runs over all compact subsets; its transition
maps are induced by the identity map of the actual pairs.  This file supplies
the colimit and its universal property, not a Poincare-duality assertion. -/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148QZCompactSupport
open R148QZRelativeCohomology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

variable (X : TopCat.{0})

local instance compactDecidableEq : DecidableEq (Compacts X) := Classical.decEq _

abbrev supportModule (n : ℕ) (K : Compacts X) : ModuleCat.{0} Scalars :=
  qzRelativeCohomology X (K : Set X)ᶜ n

abbrev supportFamily (n : ℕ) : Compacts X → Type := fun K => supportModule X n K

/-- Enlarging support reverses the corresponding complementary pair. -/
def supportMap (n : ℕ) (K L : Compacts X) (hKL : K ≤ L) :
    supportFamily X n K →ₗ[Scalars] supportFamily X n L :=
  (qzRelativeCohomologyMap (𝟙 X)
    (show Set.MapsTo (𝟙 X) (L : Set X)ᶜ (K : Set X)ᶜ from
      fun _ hx hK => hx (hKL hK)) n).hom

instance supportMap_directedSystem (n : ℕ) :
    DirectedSystem (supportFamily X n) (supportMap X n · · ·) where
  map_self {K} x := by
    change qzRelativeCohomologyMap (𝟙 X) _ n x = x
    rw [qzRelativeCohomologyMap_id]
    rfl
  map_map {K L M} hML hLK x := by
    change (qzRelativeCohomologyMap (𝟙 X) _ n ≫
      qzRelativeCohomologyMap (𝟙 X) _ n) x =
        qzRelativeCohomologyMap (𝟙 X) _ n x
    rw [← qzRelativeCohomologyMap_comp]
    rfl

/-- The genuine filtered colimit of cohomology with compact support. -/
abbrev CompactCohomology (n : ℕ) : Type :=
  Module.DirectLimit (supportFamily X n) (supportMap X n)

def supportDiagram (n : ℕ) : Compacts X ⥤ ModuleCat.{0} Scalars :=
  ModuleCat.directLimitDiagram (supportFamily X n) (supportMap X n)

def supportCocone (n : ℕ) : Cocone (supportDiagram X n) :=
  ModuleCat.directLimitCocone (supportFamily X n) (supportMap X n)

def supportIsColimit (n : ℕ) : IsColimit (supportCocone X n) :=
  ModuleCat.directLimitIsColimit (supportFamily X n) (supportMap X n)

def ofSupport (n : ℕ) (K : Compacts X) :
    supportFamily X n K →ₗ[Scalars] CompactCohomology X n :=
  Module.DirectLimit.of Scalars (Compacts X) (supportFamily X n) (supportMap X n) K

@[simp] theorem ofSupport_map (n : ℕ) (K L : Compacts X) (hKL : K ≤ L)
    (x : supportFamily X n K) :
    ofSupport X n L (supportMap X n K L hKL x) = ofSupport X n K x :=
  Module.DirectLimit.of_f

theorem exists_support_representative (n : ℕ) (z : CompactCohomology X n) :
    ∃ K x, ofSupport X n K x = z := Module.DirectLimit.exists_of z

theorem ofSupport_eq_zero_iff (n : ℕ) (K : Compacts X)
    (x : supportFamily X n K) :
    ofSupport X n K x = 0 ↔
      ∃ (L : Compacts X) (hKL : K ≤ L), supportMap X n K L hKL x = 0 := by
  constructor
  · exact Module.DirectLimit.of.zero_exact
  · rintro ⟨L, hKL, hx⟩
    rw [← ofSupport_map X n K L hKL x, hx, map_zero]

/-- Any compatible family of actual relative-cohomology maps descends. -/
def lift (n : ℕ) (M : ModuleCat.{0} Scalars)
    (f : ∀ K, supportFamily X n K →ₗ[Scalars] M)
    (hf : ∀ K L hKL x, f L (supportMap X n K L hKL x) = f K x) :
    CompactCohomology X n →ₗ[Scalars] M :=
  Module.DirectLimit.lift Scalars (Compacts X) (supportFamily X n) (supportMap X n) f hf

@[simp] theorem lift_ofSupport (n : ℕ) (M : ModuleCat.{0} Scalars)
    (f : ∀ K, supportFamily X n K →ₗ[Scalars] M)
    (hf : ∀ K L hKL x, f L (supportMap X n K L hKL x) = f K x)
    (K : Compacts X) (x : supportFamily X n K) :
    lift X n M f hf (ofSupport X n K x) = f K x := Module.DirectLimit.lift_of _ _ _

theorem lift_unique (n : ℕ) (M : ModuleCat.{0} Scalars)
    (f g : CompactCohomology X n →ₗ[Scalars] M)
    (h : ∀ K x, f (ofSupport X n K x) = g (ofSupport X n K x)) : f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨K, x, rfl⟩ := exists_support_representative X n z
  exact h K x

end RauzyN4.R148QZCompactSupport
