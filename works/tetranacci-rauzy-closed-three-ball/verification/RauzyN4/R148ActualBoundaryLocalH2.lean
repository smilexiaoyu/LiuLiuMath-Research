import RauzyN4.R148BoundaryAbsoluteHomology
import RauzyN4.OriginalBoundaryPunctureExhaustion
import RauzyN4.SingularRelativeNaturality

/-! Actual integral localization at a deleted boundary point.

The map is induced by the quotient of the genuine integer singular chain
complex.  Vanishing of the two adjacent homology groups of the subspace
makes this specified map invertible.  For the actual boundary the two
puncture vanishing statements remain explicit hypotheses.  The local
generator is the image of the already specified global integer generator.
No contractibility of the boundary, local manifold structure, or puncture
vanishing theorem is asserted here.
-/

noncomputable section
open Set CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148ActualBoundaryLocalH2

open IntegerHomology BoundaryPunctureExhaustion R148BoundaryAbsoluteHomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Localization is the homology map of the actual chain quotient. -/
def localizationMap (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    IntegerHomology.homology X n ⟶ IntegerHomology.relativeHomology X A n :=
  HomologicalComplex.homologyMap
    (cokernel.π (IntegerHomology.chains.map (IntegerHomology.inclusion X A))) n

@[simp] theorem localizationMap_eq_pairSequence (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    localizationMap X A n =
      HomologicalComplex.homologyMap (IntegerHomology.pairSequence X A).g n := rfl

/-- The quotient square retains the specified map of topological pairs. -/
@[reassoc] theorem localizationMap_naturality {X Y : TopCat.{0}}
    {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    localizationMap X A n ≫ IntegerHomology.relativeHomologyMap f hf n =
      IntegerHomology.homologyMap f n ≫ localizationMap Y B n := by
  dsimp only [localizationMap, IntegerHomology.relativeHomologyMap,
    IntegerHomology.homologyMap]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    IntegerHomology.quotient_map_comm]

/-- Nested subspaces give the literal localization triangle. -/
@[reassoc] theorem localizationMap_subset (X : TopCat.{0}) {A B : Set X}
    (hAB : A ⊆ B) (n : ℕ) :
    localizationMap X A n ≫ IntegerHomology.relativeHomologyMap (𝟙 X) hAB n =
      localizationMap X B n := by
  simpa only [IntegerHomology.homologyMap_id, Category.id_comp] using
    localizationMap_naturality (𝟙 X) hAB n

/-- At any degree, zero homology of the subspace makes localization monic. -/
theorem localizationMap_mono (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (hA : IsZero (IntegerHomology.homology (TopCat.of A) n)) :
    Mono (localizationMap X A n) := by
  change Mono (HomologicalComplex.homologyMap (IntegerHomology.pairSequence X A).g n)
  exact ((IntegerHomology.pairSequence_shortExact X A).homology_exact₂ n).mono_g
    (hA.eq_zero_of_src _)

/-- Zero homology one degree below makes positive-degree localization epic. -/
theorem localizationMap_epi (X : TopCat.{0}) (A : Set X) (d : ℕ)
    (hA : IsZero (IntegerHomology.homology (TopCat.of A) d)) :
    Epi (localizationMap X A (d + 1)) := by
  change Epi (HomologicalComplex.homologyMap
    (IntegerHomology.pairSequence X A).g (d + 1))
  exact ((IntegerHomology.pairSequence_shortExact X A).homology_exact₃
    (d + 1) d (by simp)).epi_f (hA.eq_zero_of_tgt _)

/-- This is a property of the actual quotient map, not an abstract group
isomorphism selected independently of that map. -/
theorem localizationMap_isIso (X : TopCat.{0}) (A : Set X) (d : ℕ)
    (hA_succ : IsZero (IntegerHomology.homology (TopCat.of A) (d + 1)))
    (hA_prev : IsZero (IntegerHomology.homology (TopCat.of A) d)) :
    IsIso (localizationMap X A (d + 1)) := by
  letI : Mono (localizationMap X A (d + 1)) :=
    localizationMap_mono X A (d + 1) hA_succ
  letI : Epi (localizationMap X A (d + 1)) := localizationMap_epi X A d hA_prev
  exact isIso_of_mono_of_epi (localizationMap X A (d + 1))

def localizationIso (X : TopCat.{0}) (A : Set X) (d : ℕ)
    (hA_succ : IsZero (IntegerHomology.homology (TopCat.of A) (d + 1)))
    (hA_prev : IsZero (IntegerHomology.homology (TopCat.of A) d)) :
    IntegerHomology.homology X (d + 1) ≅
      IntegerHomology.relativeHomology X A (d + 1) := by
  letI := localizationMap_isIso X A d hA_succ hA_prev
  exact asIso (localizationMap X A (d + 1))

@[simp] theorem localizationIso_hom (X : TopCat.{0}) (A : Set X) (d : ℕ)
    (hA_succ : IsZero (IntegerHomology.homology (TopCat.of A) (d + 1)))
    (hA_prev : IsZero (IntegerHomology.homology (TopCat.of A) d)) :
    (localizationIso X A d hA_succ hA_prev).hom =
      localizationMap X A (d + 1) := rfl

/-- The actual relative homology of the singleton complement. -/
abbrev BoundaryLocalHomology (p : BoundarySpace) (n : ℕ) : ModuleCat.{0} ℤ :=
  IntegerHomology.relativeHomology (TopCat.of BoundarySpace) (puncture p) n

@[simp] theorem boundaryLocalHomology_eq_singleton_complement
    (p : BoundarySpace) (n : ℕ) :
    BoundaryLocalHomology p n = IntegerHomology.relativeHomology
      (TopCat.of BoundarySpace) ({p}ᶜ : Set BoundarySpace) n := rfl

def boundaryLocalizationMap (p : BoundarySpace) (n : ℕ) :
    BoundaryIntegerHomology n ⟶ BoundaryLocalHomology p n :=
  localizationMap (TopCat.of BoundarySpace) (puncture p) n

@[simp] theorem boundaryLocalizationMap_eq_quotient (p : BoundarySpace) (n : ℕ) :
    boundaryLocalizationMap p n = HomologicalComplex.homologyMap
      (cokernel.π (IntegerHomology.chains.map
        (IntegerHomology.inclusion (TopCat.of BoundarySpace)
          ({p}ᶜ : Set BoundarySpace)))) n := rfl

/-- Only the two adjacent actual puncture groups are hypotheses. -/
def boundaryLocalH2Localization (p : BoundarySpace)
    (h1 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1))
    (h2 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 2)) :
    BoundaryIntegerHomology 2 ≅ BoundaryLocalHomology p 2 :=
  localizationIso (TopCat.of BoundarySpace) (puncture p) 1 h2 h1

@[simp] theorem boundaryLocalH2Localization_hom (p : BoundarySpace)
    (h1 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1))
    (h2 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 2)) :
    (boundaryLocalH2Localization p h1 h2).hom = boundaryLocalizationMap p 2 := rfl

/-- The local integer coordinate uses the inverse of the actual
localization followed by the accepted whole-boundary coordinate. -/
def boundaryLocalH2Equiv (p : BoundarySpace)
    (h1 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1))
    (h2 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 2)) :
    BoundaryLocalHomology p 2 ≃ₗ[ℤ] ℤ :=
  (boundaryLocalH2Localization p h1 h2).symm.toLinearEquiv.trans boundaryIntegerH2Equiv

@[simp] theorem boundaryLocalH2Equiv_localization (p : BoundarySpace)
    (h1 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1))
    (h2 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 2))
    (a : BoundaryIntegerHomology 2) :
    boundaryLocalH2Equiv p h1 h2 (boundaryLocalizationMap p 2 a) =
      boundaryIntegerH2Equiv a := by
  change boundaryIntegerH2Equiv
      ((boundaryLocalH2Localization p h1 h2).inv
        ((boundaryLocalH2Localization p h1 h2).hom a)) = boundaryIntegerH2Equiv a
  rw [Iso.hom_inv_id_apply]

/-- The same global class is localized at every actual boundary point;
this definition does not depend on any choice of a local isomorphism. -/
def boundaryLocalH2Class (p : BoundarySpace) : BoundaryLocalHomology p 2 :=
  boundaryLocalizationMap p 2 (boundaryIntegerH2Equiv.symm 1)

/-- A global generator first localized to a larger relative pair and then
to the singleton complement gives exactly the specified local class. -/
theorem boundaryLocalH2Class_from_pair (p : BoundarySpace) (A : Set BoundarySpace)
    (hA : A ⊆ puncture p) :
    IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of BoundarySpace)) hA 2
      (localizationMap (TopCat.of BoundarySpace) A 2
        (boundaryIntegerH2Equiv.symm 1)) = boundaryLocalH2Class p :=
  ConcreteCategory.congr_hom
    (localizationMap_subset (TopCat.of BoundarySpace) hA 2) (boundaryIntegerH2Equiv.symm 1)

@[simp] theorem boundaryLocalH2Equiv_class (p : BoundarySpace)
    (h1 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1))
    (h2 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 2)) :
    boundaryLocalH2Equiv p h1 h2 (boundaryLocalH2Class p) = 1 := by
  rw [boundaryLocalH2Class, boundaryLocalH2Equiv_localization,
    LinearEquiv.apply_symm_apply]

theorem boundaryLocalH2Class_eq_symm_one (p : BoundarySpace)
    (h1 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1))
    (h2 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 2)) :
    boundaryLocalH2Class p = (boundaryLocalH2Equiv p h1 h2).symm 1 := by
  apply (boundaryLocalH2Equiv p h1 h2).injective
  rw [boundaryLocalH2Equiv_class, LinearEquiv.apply_symm_apply]

theorem boundaryLocalH2Class_ne_zero (p : BoundarySpace)
    (h1 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1))
    (h2 : IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 2)) :
    boundaryLocalH2Class p ≠ 0 := by
  intro h
  have hh := congrArg (boundaryLocalH2Equiv p h1 h2) h
  rw [boundaryLocalH2Equiv_class, map_zero] at hh
  exact one_ne_zero hh

end RauzyN4.R148ActualBoundaryLocalH2
