import RauzyN4.R148QZOpenMayerVietoris

/-! The actual Mayer--Vietoris image lies in the first-side H0 kernel.

The zero composite is obtained from the original augmented short exact
sequence, namely the composite underlying `homology_exact₁`, followed by
its first biproduct projection. It is transported through the already
specified actual reduced-H0 comparison. No entire-intersection vanishing,
side connectedness, or duality assumption enters this construction.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open DifferentialGeometry.Homology

namespace RauzyN4.R148QZMVSideKernel

open R148QZReducedH0 R148QZOpenMayerVietoris

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The first component of the true MV exactness relation. -/
@[reassoc]
theorem augmentedConnecting_first_zero (X : TopCat.{0}) (s t : Set X) :
    augmentedSmallConnectingMap qzCoefficients X s t 0 ≫
      reducedSingularHomologyMap qzCoefficients
        (subspaceInclusion X (show s ∩ t ⊆ s from inter_subset_left)) 0 = 0 := by
  let S := augmentedSubspaceSmallShortComplex qzCoefficients X s t
  let π : S.X₂ ⟶ augmentedSingularChainComplex qzCoefficients (TopCat.of s) := biprod.fst
  have hπ : S.f ≫ π = augmentedSingularChainMap qzCoefficients
      (subspaceInclusion X (show s ∩ t ⊆ s from inter_subset_left)) :=
    biprod.lift_fst _ _
  have hproj : HomologicalComplex.homologyMap S.f 1 ≫
      HomologicalComplex.homologyMap π 1 =
        reducedSingularHomologyMap qzCoefficients
          (subspaceInclusion X (show s ∩ t ⊆ s from inter_subset_left)) 0 :=
    (HomologicalComplex.homologyMap_comp S.f π 1).symm.trans
      (congrArg (fun φ => HomologicalComplex.homologyMap φ 1) hπ)
  have h := congrArg
    (fun g : S.X₃.homology 2 ⟶ S.X₂.homology 1 =>
      g ≫ HomologicalComplex.homologyMap π 1)
    ((augmentedSubspaceSmallShortExact qzCoefficients X s t).δ_comp 2 1 rfl)
  calc
    augmentedSmallConnectingMap qzCoefficients X s t 0 ≫
        reducedSingularHomologyMap qzCoefficients
          (subspaceInclusion X (show s ∩ t ⊆ s from inter_subset_left)) 0 =
      augmentedSmallConnectingMap qzCoefficients X s t 0 ≫
        (HomologicalComplex.homologyMap S.f 1 ≫ HomologicalComplex.homologyMap π 1) :=
      congrArg (fun g : S.X₁.homology 1 ⟶
          (augmentedSingularChainComplex qzCoefficients (TopCat.of s)).homology 1 =>
        augmentedSmallConnectingMap qzCoefficients X s t 0 ≫ g) hproj.symm
    _ = 0 := by
      simpa only [augmentedSmallConnectingMap, S, augmentedSubspaceSmallShortComplex,
        DifferentialGeometry.ShortComplex.pushoutShortComplex, Nat.zero_add,
        Category.assoc, zero_comp] using h

@[reassoc]
theorem reducedConnecting_first_zero (X : TopCat.{0}) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    reducedMayerVietorisConnectingMap qzCoefficients X s t hs ht hcover 0 ≫
      reducedSingularHomologyMap qzCoefficients
        (subspaceInclusion X (show s ∩ t ⊆ s from inter_subset_left)) 0 = 0 := by
  simp only [reducedMayerVietorisConnectingMap, Category.assoc,
    augmentedConnecting_first_zero, comp_zero]

/-- The already defined genuine Q/Z connecting map has zero composite with
first-side reduced H0, by exactness, without any H1-vanishing premise. -/
@[reassoc]
theorem qzConnecting_first_reduced_zero (X : TopCat.{0}) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    qzOpenMayerVietorisConnectingMap X s t hs ht hcover ≫
      reducedZeroMap (subspaceInclusion X (show s ∩ t ⊆ s from inter_subset_left)) = 0 := by
  simp only [qzOpenMayerVietorisConnectingMap, Category.assoc,
    ← reducedZeroVendorIso_naturality, reducedConnecting_first_zero_assoc,
    zero_comp, comp_zero]

/-- Regard the actual connecting class in absolute H0 of the intersection. -/
def qzH0ConnectingMap (X : TopCat.{0}) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    actualPositiveH1 X ⟶ homology (TopCat.of (s ∩ t : Set X)) 0 :=
  qzOpenMayerVietorisConnectingMap X s t hs ht hcover ≫
    kernel.ι (pointAugmentation (TopCat.of (s ∩ t : Set X)))

/-- This is the actual H0 kernel relevant to the two labeled sides. -/
@[reassoc]
theorem qzH0ConnectingMap_first_zero (X : TopCat.{0}) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    qzH0ConnectingMap X s t hs ht hcover ≫
      homologyMap (IntegerHomology.setInclusion (show s ∩ t ⊆ s from inter_subset_left)) 0 = 0 := by
  change (qzOpenMayerVietorisConnectingMap X s t hs ht hcover ≫
      kernel.ι (pointAugmentation (TopCat.of (s ∩ t : Set X)))) ≫
    homologyMap (subspaceInclusion X (show s ∩ t ⊆ s from inter_subset_left)) 0 = 0
  rw [Category.assoc, ← reducedZeroMap_ι, ← Category.assoc,
    qzConnecting_first_reduced_zero, zero_comp]

/-- Factor the actual connecting map through the actual inclusion-induced
first-side H0 kernel. This map is unconditional on side homology. -/
def qzSideKernelLift (X : TopCat.{0}) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    actualPositiveH1 X ⟶ kernel (homologyMap
      (IntegerHomology.setInclusion (show s ∩ t ⊆ s from inter_subset_left)) 0) :=
  kernel.lift _ (qzH0ConnectingMap X s t hs ht hcover)
    (qzH0ConnectingMap_first_zero X s t hs ht hcover)

@[reassoc (attr := simp)]
theorem qzSideKernelLift_ι (X : TopCat.{0}) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    qzSideKernelLift X s t hs ht hcover ≫ kernel.ι (homologyMap
      (IntegerHomology.setInclusion (show s ∩ t ⊆ s from inter_subset_left)) 0) =
        qzH0ConnectingMap X s t hs ht hcover :=
  kernel.lift_ι _ _ _

/-- Injectivity comes only from the previously proved actual side-H1
vanishing criterion for the original connecting map. -/
theorem qzSideKernelLift_mono (X : TopCat.{0}) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hsH1 : IsZero (actualPositiveH1 (TopCat.of s)))
    (htH1 : IsZero (actualPositiveH1 (TopCat.of t))) :
    Mono (qzSideKernelLift X s t hs ht hcover) := by
  letI : Mono (qzOpenMayerVietorisConnectingMap X s t hs ht hcover) :=
    qzOpenMayerVietorisConnectingMap_mono X s t hs ht hcover hsH1 htH1
  letI : Mono (qzH0ConnectingMap X s t hs ht hcover) := by
    dsimp only [qzH0ConnectingMap]
    infer_instance
  exact mono_of_mono_fac (qzSideKernelLift_ι X s t hs ht hcover)

end RauzyN4.R148QZMVSideKernel
