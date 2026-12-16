import RauzyN4.R148BoundaryUniformHomotopy
import RauzyN4.R148BoundaryLocalWindingNaturality
import RauzyN4.R148BoundaryAbsoluteHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

/-!
An actual small-open inclusion contracts inside its prescribed original
open target. Consequently, after deleting the same point, its H1 image is
the specified winding image. The source need not be contractible, and
neither whole punctured H1 group is assumed to be cyclic.

The final results use actual BoundarySpace open sets and actual inclusion
maps. The vendor coefficient object ULift Z is related to IntegerHomology
by the explicit natural coefficient isomorphism, not by definitional
identification.
-/
noncomputable section

open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148OpenPunctureCyclicImage

open R148BoundaryUniformHomotopy R148BoundaryAbsoluteHomology
open R148BoundaryOpenPunctureH0 R148BoundaryOpenPunctureWinding
open R148BoundaryLocalWindingNaturality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

/-- Construct the whole homotopy on a genuine open neighborhood. Its image
lies in W; no contraction of V inside itself is asserted. -/
theorem exists_open_inclusion_homotopy (W : Set BoundarySpace)
    (hW : IsOpen W) (p : W) :
    ∃ (V : Set BoundarySpace) (hV : IsOpen V) (hpV : p.val ∈ V)
      (hVW : V ⊆ W),
      (ContinuousMap.inclusion hVW).Homotopic (ContinuousMap.const V p) := by
  obtain ⟨D⟩ := openConnector_nonempty W hW
  let V : Set BoundarySpace := {x | (p.val,x) ∈ D.near} ∩ W
  have hV : IsOpen V :=
    (D.isOpen_near.preimage (continuous_const.prodMk continuous_id)).inter hW
  have hpV : p.val ∈ V := ⟨D.diagonal p.val p.property,p.property⟩
  have hVW : V ⊆ W := inter_subset_right
  let pair : C(V,D.near) := {
    toFun x := ⟨(p.val,x.val),x.property.1⟩
    continuous_toFun :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  let H : (ContinuousMap.const V p).Homotopy (ContinuousMap.inclusion hVW) := {
    toFun z := D.join (z.1,pair z.2)
    continuous_toFun := D.join.continuous.comp
      (continuous_fst.prodMk (pair.continuous.comp continuous_snd))
    map_zero_left x := Subtype.ext (D.start (pair x))
    map_one_left x := Subtype.ext (D.finish (pair x)) }
  exact ⟨V,hV,hpV,hVW,⟨H.symm⟩⟩

/-- Transfer zero for the same actual map through the natural coefficient
comparison. This does not identify ULift Z with Z by reduction. -/
theorem integerHomologyMap_zero_of_vendorMap_zero (n : ℕ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hf : integralSingularHomologyMap n f = 0) :
    IntegerHomology.homologyMap (TopCat.ofHom f) n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hn := integerCoefficientIso_naturality n f
    ((integerCoefficientIso n X).inv z)
  rw [Iso.inv_hom_id_apply,hf,LinearMap.zero_apply,map_zero] at hn
  exact hn

/-- Only the inclusion map is annihilated. No statement that H1(V)=0 is
used in either coefficient convention. -/
theorem exists_open_inclusion_H1_zero (W : Set BoundarySpace)
    (hW : IsOpen W) (p : W) :
    ∃ (V : Set BoundarySpace) (hV : IsOpen V) (hpV : p.val ∈ V)
      (hVW : V ⊆ W),
      (ContinuousMap.inclusion hVW).Homotopic (ContinuousMap.const V p) ∧
      integralSingularHomologyMap 1 (ContinuousMap.inclusion hVW) = 0 ∧
      IntegerHomology.homologyMap
        (TopCat.ofHom (ContinuousMap.inclusion hVW)) 1 = 0 := by
  obtain ⟨V,hV,hpV,hVW,hh⟩ := exists_open_inclusion_homotopy W hW p
  have hr : integralSingularHomologyMap 1 (ContinuousMap.inclusion hVW) = 0 :=
    (integralSingularHomologyMap_homotopic 1 hh).trans
      (integralSingularHomologyMap_const 1 one_ne_zero p)
  exact ⟨V,hV,hpV,hVW,hh,hr,
    integerHomologyMap_zero_of_vendorMap_zero 1 (ContinuousMap.inclusion hVW) hr⟩

/-- The actual square obtained by filling the same deleted point before
or after the open inclusion, in every degree. -/
theorem deletedInclusion_fill_square {V W : Set BoundarySpace}
    (hVW : V ⊆ W) (p : V) (n : ℕ) :
    IntegerHomology.homologyMap (deletedOpenInclusion hVW p) n ≫
        punctureInclusion W ⟨p.val,hVW p.property⟩ n =
      punctureInclusion V p n ≫
        IntegerHomology.homologyMap
          (TopCat.ofHom (ContinuousMap.inclusion hVW)) n := by
  have hs := congrArg
    (fun f : TopCat.of ({p}ᶜ : Set V) ⟶ TopCat.of W =>
      IntegerHomology.homologyMap f n)
    (IntegerHomology.inclusion_subspace_comm
      (TopCat.ofHom (ContinuousMap.inclusion hVW)) (openPairMapsTo hVW p))
  simpa only [IntegerHomology.homologyMap_comp,punctureInclusion,
    deletedOpenInclusion] using hs.symm

/-- The filling square places every deleted-inclusion image in the actual
winding kernel. No cyclicity of either whole H1 group is a hypothesis. -/
theorem deletedInclusion_integer_image_winding {V W : Set BoundarySpace}
    (hW : IsOpen W) (hVW : V ⊆ W) (p : V)
    (hzero : IntegerHomology.homologyMap
      (TopCat.ofHom (ContinuousMap.inclusion hVW)) 1 = 0)
    (z : IntegerHomology.homology (TopCat.of ({p}ᶜ : Set V)) 1) :
    ∃ n : ℤ, IntegerHomology.homologyMap (deletedOpenInclusion hVW p) 1 z =
      windingMap W hW ⟨p.val,hVW p.property⟩ n := by
  have hs : IntegerHomology.homologyMap (deletedOpenInclusion hVW p) 1 ≫
      punctureInclusion W ⟨p.val,hVW p.property⟩ 1 = 0 := by
    rw [deletedInclusion_fill_square,hzero,comp_zero]
  have hz := ConcreteCategory.congr_hom hs z
  change punctureInclusion W ⟨p.val,hVW p.property⟩ 1
    (IntegerHomology.homologyMap (deletedOpenInclusion hVW p) 1 z) = 0 at hz
  obtain ⟨n,hn⟩ := (windingMap_exact W hW ⟨p.val,hVW p.property⟩ _).mp hz
  exact ⟨n,hn.symm⟩

/-- The same specified winding homomorphism in the vendor's actual
integral singular homology, with the coefficient comparison displayed. -/
def rawWindingMap (W : Set BoundarySpace) (hW : IsOpen W) (p : W) :
    ℤ →ₗ[ℤ] integralSingularHomology 1 ({p}ᶜ : Set W) :=
  (integerCoefficientIso 1 ({p}ᶜ : Set W)).inv.hom.comp (windingMap W hW p)

@[simp] theorem rawWindingMap_integerCoefficientIso (W : Set BoundarySpace)
    (hW : IsOpen W) (p : W) (n : ℤ) :
    (integerCoefficientIso 1 ({p}ᶜ : Set W)).hom (rawWindingMap W hW p n) =
      windingMap W hW p n := by
  change (integerCoefficientIso 1 ({p}ᶜ : Set W)).hom
    ((integerCoefficientIso 1 ({p}ᶜ : Set W)).inv (windingMap W hW p n)) = _
  exact Iso.inv_hom_id_apply _ _

/-- This is the raw-coefficient cyclic-image interface for the actual MV
map: f is exactly the continuous deleted-open inclusion. -/
theorem deletedInclusion_raw_image_winding {V W : Set BoundarySpace}
    (hW : IsOpen W) (hVW : V ⊆ W) (p : V)
    (hzero : IntegerHomology.homologyMap
      (TopCat.ofHom (ContinuousMap.inclusion hVW)) 1 = 0)
    (z : integralSingularHomology 1 ({p}ᶜ : Set V)) :
    ∃ n : ℤ,
      integralSingularHomologyMap 1 (deletedOpenInclusion hVW p).hom z =
        rawWindingMap W hW ⟨p.val,hVW p.property⟩ n := by
  obtain ⟨n,hn⟩ := deletedInclusion_integer_image_winding hW hVW p hzero
    ((integerCoefficientIso 1 ({p}ᶜ : Set V)).hom z)
  refine ⟨n,?_⟩
  apply (moduleCatIsoLinearEquiv
    (integerCoefficientIso 1 ({(⟨p.val,hVW p.property⟩ : W)}ᶜ : Set W))).injective
  change (integerCoefficientIso 1 ({(⟨p.val,hVW p.property⟩ : W)}ᶜ : Set W)).hom
      (integralSingularHomologyMap 1 (deletedOpenInclusion hVW p).hom z) =
    (integerCoefficientIso 1 ({(⟨p.val,hVW p.property⟩ : W)}ᶜ : Set W)).hom
      (rawWindingMap W hW ⟨p.val,hVW p.property⟩ n)
  rw [rawWindingMap_integerCoefficientIso]
  exact (integerCoefficientIso_naturality 1 (deletedOpenInclusion hVW p).hom z).symm.trans hn

/-- Properness makes the specified winding parametrization injective in
the vendor convention as well. -/
theorem rawWindingMap_injective (W : Set BoundarySpace) (hW : IsOpen W)
    (hproper : W ≠ univ) (p : W) : Function.Injective (rawWindingMap W hW p) := by
  intro a b hab
  apply windingMap_injective W hW hproper p
  have he := congrArg
    (fun z : integralSingularHomology 1 ({p}ᶜ : Set W) =>
      (integerCoefficientIso 1 ({p}ᶜ : Set W)).hom z) hab
  simpa only [rawWindingMap_integerCoefficientIso] using he

/-- For every actual original open neighborhood, construct the source open
set and supply both actual cyclic-image maps. Only the filled inclusion
contracts; the deleted target's whole H1 is left unrestricted. -/
theorem exists_open_puncture_cyclic_image (W : Set BoundarySpace)
    (hW : IsOpen W) (p : W) :
    ∃ (V : Set BoundarySpace) (hV : IsOpen V) (hpV : p.val ∈ V)
      (hVW : V ⊆ W),
      (ContinuousMap.inclusion hVW).Homotopic (ContinuousMap.const V p) ∧
      integralSingularHomologyMap 1 (ContinuousMap.inclusion hVW) = 0 ∧
      IntegerHomology.homologyMap
        (TopCat.ofHom (ContinuousMap.inclusion hVW)) 1 = 0 ∧
      (∀ z : IntegerHomology.homology (TopCat.of ({(⟨p.val,hpV⟩ : V)}ᶜ : Set V)) 1,
        ∃ n : ℤ, IntegerHomology.homologyMap
          (deletedOpenInclusion hVW (⟨p.val,hpV⟩ : V)) 1 z = windingMap W hW p n) ∧
      (∀ z : integralSingularHomology 1 ({(⟨p.val,hpV⟩ : V)}ᶜ : Set V),
        ∃ n : ℤ, integralSingularHomologyMap 1
          (deletedOpenInclusion hVW (⟨p.val,hpV⟩ : V)).hom z = rawWindingMap W hW p n) := by
  obtain ⟨V,hV,hpV,hVW,hh,hr,hi⟩ := exists_open_inclusion_H1_zero W hW p
  refine ⟨V,hV,hpV,hVW,hh,hr,hi,?_,?_⟩
  · intro z
    exact deletedInclusion_integer_image_winding hW hVW (⟨p.val,hpV⟩ : V) hi z
  · intro z
    exact deletedInclusion_raw_image_winding hW hVW (⟨p.val,hpV⟩ : V) hi z

/-- In a proper target the integer coefficients of all actual raw-image
classes are unique. The existence of the source neighborhood and its
cyclic-image property have already been proved, not assumed. -/
theorem exists_proper_open_puncture_unique_cyclic_image (W : Set BoundarySpace)
    (hW : IsOpen W) (hproper : W ≠ univ) (p : W) :
    ∃ (V : Set BoundarySpace) (hV : IsOpen V) (hpV : p.val ∈ V)
      (hVW : V ⊆ W),
      (ContinuousMap.inclusion hVW).Homotopic (ContinuousMap.const V p) ∧
      integralSingularHomologyMap 1 (ContinuousMap.inclusion hVW) = 0 ∧
      (∀ z : integralSingularHomology 1 ({(⟨p.val,hpV⟩ : V)}ᶜ : Set V),
        ∃! n : ℤ, integralSingularHomologyMap 1
          (deletedOpenInclusion hVW (⟨p.val,hpV⟩ : V)).hom z = rawWindingMap W hW p n) := by
  obtain ⟨V,hV,hpV,hVW,hh,hr,_,_,himage⟩ := exists_open_puncture_cyclic_image W hW p
  refine ⟨V,hV,hpV,hVW,hh,hr,?_⟩
  intro z
  obtain ⟨n,hn⟩ := himage z
  refine ⟨n,hn,?_⟩
  intro m hm
  exact rawWindingMap_injective W hW hproper p (hm.symm.trans hn)

end RauzyN4.R148OpenPunctureCyclicImage
