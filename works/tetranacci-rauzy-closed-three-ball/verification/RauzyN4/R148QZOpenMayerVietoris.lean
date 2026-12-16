import RauzyN4.R148QZReducedH0
import DifferentialGeometry.Topology.Homology.Reduced.MayerVietorisNaturality
import DifferentialGeometry.Topology.Homology.Reduced.Comparison

/-!
Actual open-cover Mayer--Vietoris in degree one with the project's Q/Z
coefficient object.

The vendor reduced theory uses the augmented singular complex and therefore
returns `reducedSingularHomology R X 0` on an intersection.  The project
records the same reduced degree-zero object as the kernel
`R148QZReducedH0.reducedZero X` of the actual Q/Z augmentation.  The bridge
below is an explicit natural isomorphism between these two presentations.
Likewise, the source in degree one is the actual positive singular homology
`R148QZReducedH0.homology X 1`, transported to the vendor reduced model by
the vendor's positive-degree comparison isomorphism.

No contractibility of either open side is assumed.  The connecting map is
proved monic only from the actual positive H1 vanishing of the two sides,
using the vendor Mayer--Vietoris exact sequence.  No puncture, local H2, or
unconditional deleted-boundary conclusion is asserted here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open DifferentialGeometry.Homology

namespace RauzyN4.R148QZOpenMayerVietoris

open R148QZReducedH0

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The actual coefficient object used by the project's Q/Z singular chains. -/
abbrev qzCoefficients : ModuleCat.{0} ℤ := R148QZReducedH0.coefficients

/-- The vendor's augmented-complex reduced H0 model. -/
abbrev vendorReducedH0 (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  reducedSingularHomology qzCoefficients X 0

/-- The actual positive-degree Q/Z singular H1 object. -/
abbrev actualPositiveH1 (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  R148QZReducedH0.homology X 1

/-- The actual map on positive Q/Z H1. -/
abbrev actualPositiveH1Map {X Y : TopCat.{0}} (f : X ⟶ Y) :
    actualPositiveH1 X ⟶ actualPositiveH1 Y :=
  R148QZReducedH0.homologyMap f 1

/-- The vendor's reduced H1 map before transport to the actual positive H1. -/
abbrev vendorPositiveH1Map {X Y : TopCat.{0}} (f : X ⟶ Y) :
    reducedSingularHomology qzCoefficients X 1 ⟶
      reducedSingularHomology qzCoefficients Y 1 :=
  reducedSingularHomologyMap qzCoefficients f 1

/-! ## The actual reduced-H0 bridge -/

private theorem pointAugmentation_eq_ssetAugmentation (X : TopCat.{0}) :
    R148QZReducedH0.pointAugmentation X =
      (TopCat.toSSet.obj X).homology₀ε qzCoefficients :=
  R148QZReducedH0.pointAugmentation_eq_singularAugmentation X

/--
The explicit bridge from the vendor's reduced H0 to the project's actual
augmentation kernel.  The equality of augmentations is used only to identify
the two kernel diagrams; the coefficient object remains the actual
`ModuleCat.of ℤ QZ` throughout.
-/
def reducedZeroVendorIso (X : TopCat.{0}) :
    vendorReducedH0 X ≅ R148QZReducedH0.reducedZero X :=
  (reducedSingularHomologyZeroIso qzCoefficients X) ≪≫
    (ModuleCat.kernelIsoKer ((TopCat.toSSet.obj X).homology₀ε qzCoefficients)).symm ≪≫
      kernelIsoOfEq (pointAugmentation_eq_ssetAugmentation X).symm

@[reassoc]
theorem reducedZeroVendorIso_hom_ι (X : TopCat.{0}) :
    (reducedZeroVendorIso X).hom ≫
        kernel.ι (R148QZReducedH0.pointAugmentation X) =
        (reducedSingularHomologyZeroIso qzCoefficients X).hom ≫
        (ModuleCat.kernelIsoKer ((TopCat.toSSet.obj X).homology₀ε qzCoefficients)).inv ≫
          kernel.ι ((TopCat.toSSet.obj X).homology₀ε qzCoefficients) := by
  simp only [reducedZeroVendorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    kernelIsoOfEq_hom_comp_ι]

/-- Naturality of the reduced-H0 bridge for the specified actual maps. -/
@[reassoc]
theorem reducedZeroVendorIso_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    reducedSingularHomologyMap qzCoefficients f 0 ≫
        (reducedZeroVendorIso Y).hom =
      (reducedZeroVendorIso X).hom ≫
        R148QZReducedH0.reducedZeroMap f := by
  apply (cancel_mono (kernel.ι (R148QZReducedH0.pointAugmentation Y))).1
  have hx := ModuleCat.kernelIsoKer_inv_kernel_ι
    ((TopCat.toSSet.obj X).homology₀ε qzCoefficients)
  have hy := ModuleCat.kernelIsoKer_inv_kernel_ι
    ((TopCat.toSSet.obj Y).homology₀ε qzCoefficients)
  simp only [Category.assoc, reducedZeroVendorIso_hom_ι,
    reducedZeroVendorIso_hom_ι_assoc,
    R148QZReducedH0.reducedZeroMap_ι, hx, hy, reassoc_of% hx]
  ext x
  exact ConcreteCategory.congr_hom
    (reducedSingularHomologyZeroIso_naturality qzCoefficients f) x

/-! ## The actual positive-H1 comparison -/

/-- The vendor reduced H1 model and the project's actual positive H1. -/
def positiveH1VendorIso (X : TopCat.{0}) :
    reducedSingularHomology qzCoefficients X 1 ≅ actualPositiveH1 X :=
  reducedSingularHomologySuccIso qzCoefficients X 0

@[reassoc]
theorem positiveH1VendorIso_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    vendorPositiveH1Map f ≫ (positiveH1VendorIso Y).hom =
      (positiveH1VendorIso X).hom ≫ actualPositiveH1Map f := by
  exact reducedSingularHomologySuccIso_naturality qzCoefficients f 0

theorem positiveH1VendorIso_inv_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    actualPositiveH1Map f ≫ (positiveH1VendorIso Y).inv =
      (positiveH1VendorIso X).inv ≫ vendorPositiveH1Map f := by
  apply (cancel_mono (positiveH1VendorIso Y).hom).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [positiveH1VendorIso_naturality]
  simp

/-! ## The actual Q/Z connecting map and its naturality -/

/--
The actual Q/Z degree-one open Mayer--Vietoris connecting map.  Its source is
the project's positive H1 and its target is the project's actual reduced H0
of the literal intersection.
-/
def qzOpenMayerVietorisConnectingMap
    (X : TopCat.{0}) (s t : Set X)
    (hsO : IsOpen s) (htO : IsOpen t)
    (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    actualPositiveH1 X ⟶
      R148QZReducedH0.reducedZero (TopCat.of ↥(s ∩ t)) :=
  (positiveH1VendorIso X).inv ≫
      (reducedMayerVietorisConnectingMap qzCoefficients X s t hsO htO hcover 0) ≫
        (reducedZeroVendorIso (TopCat.of ↥(s ∩ t))).hom

/-- Naturality for actual maps of open two-covers. -/
@[reassoc]
theorem qzOpenMayerVietorisConnectingMap_naturality
    {X Y : TopCat.{0}} {s t : Set X} {s' t' : Set Y}
    (f : X ⟶ Y)
    (hs : Set.MapsTo f s s') (ht : Set.MapsTo f t t')
    (hsO : IsOpen s) (htO : IsOpen t)
    (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hsO' : IsOpen s') (htO' : IsOpen t')
    (hcover' : ∀ y : Y, y ∈ s' ∨ y ∈ t') :
    actualPositiveH1Map f ≫
        qzOpenMayerVietorisConnectingMap Y s' t' hsO' htO' hcover' =
      qzOpenMayerVietorisConnectingMap X s t hsO htO hcover ≫
        R148QZReducedH0.reducedZeroMap
          (relativeSubspaceMap f (hs.inter_inter ht)) := by
  calc
    actualPositiveH1Map f ≫
          qzOpenMayerVietorisConnectingMap Y s' t' hsO' htO' hcover' =
        (actualPositiveH1Map f ≫ (positiveH1VendorIso Y).inv) ≫
          (reducedMayerVietorisConnectingMap qzCoefficients Y s' t'
            hsO' htO' hcover' 0) ≫
            (reducedZeroVendorIso (TopCat.of ↥(s' ∩ t'))).hom := by
      simp only [qzOpenMayerVietorisConnectingMap, Category.assoc]
    _ = ((positiveH1VendorIso X).inv ≫ vendorPositiveH1Map f) ≫
          (reducedMayerVietorisConnectingMap qzCoefficients Y s' t'
            hsO' htO' hcover' 0) ≫
            (reducedZeroVendorIso (TopCat.of ↥(s' ∩ t'))).hom := by
      rw [positiveH1VendorIso_inv_naturality]
    _ = (positiveH1VendorIso X).inv ≫
          (reducedMayerVietorisConnectingMap qzCoefficients X s t
            hsO htO hcover 0 ≫
            reducedSingularHomologyMap qzCoefficients
              (relativeSubspaceMap f (hs.inter_inter ht)) 0) ≫
            (reducedZeroVendorIso (TopCat.of ↥(s' ∩ t'))).hom := by
      simpa only [vendorPositiveH1Map, Category.assoc] using
        congrArg
          (fun g : reducedSingularHomology qzCoefficients X 1 ⟶
              vendorReducedH0 (TopCat.of ↥(s' ∩ t')) =>
            (positiveH1VendorIso X).inv ≫ g ≫
              (reducedZeroVendorIso (TopCat.of ↥(s' ∩ t'))).hom)
          (reducedMayerVietorisConnectingMap_naturality qzCoefficients f hs ht
            hsO htO hcover hsO' htO' hcover' 0)
    _ = (positiveH1VendorIso X).inv ≫
          (reducedMayerVietorisConnectingMap qzCoefficients X s t
            hsO htO hcover 0 ≫
            ((reducedZeroVendorIso (TopCat.of ↥(s ∩ t))).hom ≫
              R148QZReducedH0.reducedZeroMap
                (relativeSubspaceMap f (hs.inter_inter ht)))) := by
      simpa only [Category.assoc] using
        congrArg
          (fun g : vendorReducedH0 (TopCat.of ↥(s ∩ t)) ⟶
              R148QZReducedH0.reducedZero (TopCat.of ↥(s' ∩ t')) =>
            (positiveH1VendorIso X).inv ≫
              reducedMayerVietorisConnectingMap qzCoefficients X s t hsO htO hcover 0 ≫ g)
          (reducedZeroVendorIso_naturality (relativeSubspaceMap f (hs.inter_inter ht)))
    _ = qzOpenMayerVietorisConnectingMap X s t hsO htO hcover ≫
          R148QZReducedH0.reducedZeroMap
            (relativeSubspaceMap f (hs.inter_inter ht)) := by
      simp only [qzOpenMayerVietorisConnectingMap, Category.assoc]

/-! ## Monomorphy from actual positive H1 vanishing -/

/--
The vendor connecting map is monic when the actual positive Q/Z H1 of both
open sides is zero.  The proof uses the exact sequence at the vendor's
augmented degree `2`; the reduced H0 target is retained through the explicit
bridge above.
-/
theorem qzOpenMayerVietorisConnectingMap_mono
    (X : TopCat.{0}) (s t : Set X)
    (hsO : IsOpen s) (htO : IsOpen t)
    (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hsH1 : IsZero (actualPositiveH1 (TopCat.of s)))
    (htH1 : IsZero (actualPositiveH1 (TopCat.of t))) :
    Mono (qzOpenMayerVietorisConnectingMap X s t hsO htO hcover) := by
  have hs' : IsZero
      (reducedSingularHomology qzCoefficients (TopCat.of s) 1) :=
    hsH1.of_iso (positiveH1VendorIso (TopCat.of s))
  have ht' : IsZero
      (reducedSingularHomology qzCoefficients (TopCat.of t) 1) :=
    htH1.of_iso (positiveH1VendorIso (TopCat.of t))
  have hmiddle : IsZero
      ((augmentedSubspaceSmallShortComplex qzCoefficients X s t).X₂.homology 2) :=
    IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨hs', ht'⟩)
      (DifferentialGeometry.HomologicalComplex.homologyBiprodIso
        (augmentedSingularChainComplex qzCoefficients (TopCat.of s))
        (augmentedSingularChainComplex qzCoefficients (TopCat.of t)) 2)
  have hδ : Mono (augmentedSmallConnectingMap qzCoefficients X s t 0) := by
    have hExact :=
      (augmentedSubspaceSmallShortExact qzCoefficients X s t).homology_exact₃
        2 1 rfl
    apply hExact.mono_g
    exact hmiddle.eq_of_src _ _
  letI : Mono (augmentedSmallConnectingMap qzCoefficients X s t 0) := hδ
  dsimp only [qzOpenMayerVietorisConnectingMap, reducedMayerVietorisConnectingMap]
  infer_instance

end RauzyN4.R148QZOpenMayerVietoris
