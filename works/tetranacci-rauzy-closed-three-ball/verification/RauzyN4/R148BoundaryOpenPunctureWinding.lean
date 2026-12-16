import RauzyN4.R148BoundaryOpenPunctureH0
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The exact local winding subgroup of every PROPER open boundary set.
Deleting p contributes one specified copy of Z to H1, with no claim that
all of the punctured H1 is Z, or that the neighborhood is a disk.
Properness is essential: the full boundary's fundamental class makes the
corresponding connecting map zero instead of injective. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryOpenPunctureWinding
open R148BoundaryOpenPunctureH0 R148ActualOpenLocalHomology
open R148ActualBoundaryLocalH2 R148ActualPunctureH2
open BoundaryPunctureExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

abbrev punctureConnecting (U : Set BoundarySpace) (p : U) :=
  IntegerHomology.connecting (TopCat.of U) ({p}ᶜ : Set U) 1

/-- A proper open set factors through an ACTUAL punctured whole boundary,
so its absolute H2 image in the whole boundary is zero. -/
theorem properOpen_absoluteH2Map_zero (U : Set BoundarySpace) (hp : U ≠ univ) :
    IntegerHomology.homologyMap (TopCat.ofHom (singularSubspaceInclusion U)) 2 = 0 := by
  have hex : ∃ q : BoundarySpace, q ∉ U := by
    by_contra h
    apply hp
    apply Set.eq_univ_of_forall
    intro q
    by_contra hq
    exact h ⟨q,hq⟩
  obtain ⟨q,hq⟩ := hex
  let f : C(U,puncture q) :=
    ⟨fun u => ⟨u.val, fun he => hq (he ▸ u.property)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hf : TopCat.ofHom f ≫ IntegerHomology.inclusion (TopCat.of BoundarySpace) (puncture q) =
      TopCat.ofHom (singularSubspaceInclusion U) := rfl
  rw [← hf, IntegerHomology.homologyMap_comp,
    (actualPunctureH2_isZero q).eq_zero_of_tgt
      (IntegerHomology.homologyMap (TopCat.ofHom f) 2), zero_comp]

/-- Naturality with the actual open inclusion, followed by open excision,
forces the original localization H2(U) -> H2(U,U-p) to vanish. -/
theorem properOpen_localization_zero (U : Set BoundarySpace) (hU : IsOpen U)
    (hp : U ≠ univ) (p : U) :
    localizationMap (TopCat.of U) ({p}ᶜ : Set U) 2 = 0 := by
  letI := openLocalInclusion_isIso U hU p 2
  have h := localizationMap_naturality
    (A := ({p}ᶜ : Set U)) (B := ({p.val}ᶜ : Set BoundarySpace))
    (TopCat.ofHom (singularSubspaceInclusion U))
    (neighborhoodPointComplement_mapsTo p.val U p.property) 2
  rw [properOpen_absoluteH2Map_zero U hp, zero_comp] at h
  apply (cancel_mono (openLocalInclusion U p 2)).1
  change localizationMap (TopCat.of U) ({p}ᶜ : Set U) 2 ≫
    openLocalInclusion U p 2 = 0 at h
  simpa only [zero_comp] using h

theorem properOpen_punctureConnecting_mono (U : Set BoundarySpace) (hU : IsOpen U)
    (hp : U ≠ univ) (p : U) : Mono (punctureConnecting U p) := by
  have hs := IntegerHomology.pairSequence_shortExact (TopCat.of U) ({p}ᶜ : Set U)
  exact (hs.homology_exact₃ 2 1 (by simp)).mono_g
    (properOpen_localization_zero U hU hp p)

/-- No arbitrary winding functional is postulated: this is the original
connecting homomorphism after the inverse of the common local coordinate. -/
def windingMap (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    ℤ →ₗ[ℤ] IntegerHomology.homology (TopCat.of ({p}ᶜ : Set U)) 1 :=
  (punctureConnecting U p).hom.comp (actualOpenLocalH2Equiv U hU p).symm.toLinearMap

def windingClass (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    IntegerHomology.homology (TopCat.of ({p}ᶜ : Set U)) 1 :=
  punctureConnecting U p (actualOpenLocalGenerator U hU p)

@[simp] theorem windingMap_one (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    windingMap U hU p 1 = windingClass U hU p := by
  have hg : (actualOpenLocalH2Equiv U hU p).symm 1 = actualOpenLocalGenerator U hU p := by
    apply (actualOpenLocalH2Equiv U hU p).injective
    simp only [LinearEquiv.apply_symm_apply, actualOpenLocalH2Equiv_generator]
  change punctureConnecting U p ((actualOpenLocalH2Equiv U hU p).symm 1) = _
  rw [hg]
  rfl

theorem windingMap_injective (U : Set BoundarySpace) (hU : IsOpen U)
    (hp : U ≠ univ) (p : U) : Function.Injective (windingMap U hU p) := by
  letI := properOpen_punctureConnecting_mono U hU hp p
  have hi : Function.Injective (punctureConnecting U p) :=
    (ModuleCat.mono_iff_injective (punctureConnecting U p)).mp inferInstance
  intro a b hab
  apply (actualOpenLocalH2Equiv U hU p).symm.injective
  apply hi
  exact hab

/-- Exactness at punctured H1: every class killed by filling the specified
point is an integer multiple of the same oriented winding class. -/
theorem windingMap_exact (U : Set BoundarySpace) (hU : IsOpen U) (p : U)
    (z : IntegerHomology.homology (TopCat.of ({p}ᶜ : Set U)) 1) :
    punctureInclusion U p 1 z = 0 ↔ ∃ k : ℤ, windingMap U hU p k = z := by
  have hs := IntegerHomology.pairSequence_shortExact (TopCat.of U) ({p}ᶜ : Set U)
  have hex := (ShortComplex.moduleCat_exact_iff _).mp (hs.homology_exact₁ 2 1 (by simp))
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := hex z hz
    refine ⟨actualOpenLocalH2Equiv U hU p a, ?_⟩
    change punctureConnecting U p a = z at ha
    change punctureConnecting U p
      ((actualOpenLocalH2Equiv U hU p).symm (actualOpenLocalH2Equiv U hU p a)) = z
    rw [LinearEquiv.symm_apply_apply]
    exact ha
  · rintro ⟨k,rfl⟩
    exact ConcreteCategory.congr_hom (hs.δ_comp 2 1 (by simp))
      ((actualOpenLocalH2Equiv U hU p).symm k)

/-- Relative H1=0 also proves surjectivity of the specified H1 inclusion. -/
theorem punctureInclusionH1_epi (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    Epi (punctureInclusion U p 1) := by
  have hs := IntegerHomology.pairSequence_shortExact (TopCat.of U) ({p}ᶜ : Set U)
  exact (hs.homology_exact₂ 1).epi_f
    ((actualOpenLocalHomology_isZero U hU p 1 (by decide)).eq_zero_of_tgt _)

/-- The equivalence is with the literal kernel of the actual inclusion. -/
def windingKernelEquiv (U : Set BoundarySpace) (hU : IsOpen U)
    (hp : U ≠ univ) (p : U) :
    ℤ ≃ₗ[ℤ] LinearMap.ker (punctureInclusion U p 1).hom := by
  let f : ℤ →+ LinearMap.ker (punctureInclusion U p 1).hom :=
    { toFun := fun k => ⟨windingMap U hU p k,
        (windingMap_exact U hU p _).mpr ⟨k,rfl⟩⟩
      map_zero' := Subtype.ext (map_zero (windingMap U hU p))
      map_add' := fun a b => Subtype.ext (map_add (windingMap U hU p) a b) }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact windingMap_injective U hU hp p (congrArg Subtype.val h)
    · intro z
      obtain ⟨k,hk⟩ := (windingMap_exact U hU p z.val).mp z.property
      exact ⟨k,Subtype.ext hk⟩
  exact (AddEquiv.ofBijective f hf).toIntLinearEquiv

@[simp] theorem windingKernelEquiv_val (U : Set BoundarySpace) (hU : IsOpen U)
    (hp : U ≠ univ) (p : U) (k : ℤ) :
    (windingKernelEquiv U hU hp p k).val = windingMap U hU p k := rfl

theorem windingClass_ne_zero (U : Set BoundarySpace) (hU : IsOpen U)
    (hp : U ≠ univ) (p : U) : windingClass U hU p ≠ 0 := by
  intro h
  have he : windingMap U hU p 1 = windingMap U hU p 0 := by simp [h]
  exact one_ne_zero (windingMap_injective U hU hp p he)

/-- Uniqueness is integral, so it does not discard torsion information. -/
theorem unique_winding_coefficient (U : Set BoundarySpace) (hU : IsOpen U)
    (hp : U ≠ univ) (p : U)
    (z : IntegerHomology.homology (TopCat.of ({p}ᶜ : Set U)) 1)
    (hz : punctureInclusion U p 1 z = 0) :
    ∃! k : ℤ, windingMap U hU p k = z := by
  obtain ⟨k,hk⟩ := (windingMap_exact U hU p z).mp hz
  exact ⟨k,hk,fun l hl => windingMap_injective U hU hp p (hl.trans hk.symm)⟩

end RauzyN4.R148BoundaryOpenPunctureWinding
