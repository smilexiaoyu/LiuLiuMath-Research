import RauzyN4.CanonicalLocalHomologyBridge
import RauzyN4.OriginalRootRelativeFundamentalClass

/-! Actual open-neighborhood excision inside each unchanged original root.
No local H2 value is assumed: the remaining interior generator question is
transported exactly to the genuine intrinsic-open neighborhood. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.CanonicalLocalBridge
set_option maxHeartbeats 4000000

theorem rootIntrinsicInterior_isOpen (r : Fin 12) :
    IsOpen (rootIntrinsicInterior r) := by
  change IsOpen {x : rootContact r |
    (rootBoundaryFaceHomeomorph r x).val ∈ interior (boundaryFace r)}
  exact isOpen_interior.preimage
    (continuous_subtype_val.comp (rootBoundaryFaceHomeomorph r).continuous)

def localHomologyNeighborhoodProjectIso {X : Type} [TopologicalSpace X] [T1Space X]
    (n : ℕ) (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    IntegerHomology.relativeHomology (TopCat.of U)
        ({(⟨x,hx⟩ : U)}ᶜ : Set U) n ≅
      IntegerHomology.relativeHomology (TopCat.of X) ({x}ᶜ : Set X) n :=
  (localHomologyCoeffIso U (⟨x,hx⟩ : U) n).symm ≪≫
    integralLocalHomologyNeighborhoodIso n x U hU hx ≪≫
    localHomologyCoeffIso X x n

def originalRootLocalNeighborhoodProjectIso (r : Fin 12) (x : rootContact r)
    (U : Set (rootContact r)) (hU : IsOpen U) (hx : x ∈ U) (n : ℕ) :
    IntegerHomology.relativeHomology (TopCat.of U)
        ({(⟨x,hx⟩ : U)}ᶜ : Set U) n ≅
      OriginalIntegralHomology.rootLocalHomology r x n := by
  change IntegerHomology.relativeHomology (TopCat.of U)
      ({(⟨x,hx⟩ : U)}ᶜ : Set U) n ≅
    IntegerHomology.relativeHomology (TopCat.of (rootContact r))
      (OriginalIntegralHomology.puncturedRoot r x) n
  rw [puncturedRoot_eq_compl_singleton r x]
  exact localHomologyNeighborhoodProjectIso n x U hU hx

def intrinsicInteriorCanonicalLocalIso (r : Fin 12)
    (x : rootIntrinsicInterior r) (n : ℕ) :
    integralLocalHomology n x ≅ integralLocalHomology n (x.val : rootContact r) :=
  integralLocalHomologyNeighborhoodIso n x.val (rootIntrinsicInterior r)
    (rootIntrinsicInterior_isOpen r) x.property

def intrinsicInteriorProjectLocalIso (r : Fin 12)
    (x : rootIntrinsicInterior r) (n : ℕ) :
    IntegerHomology.relativeHomology (TopCat.of (rootIntrinsicInterior r))
        ({x}ᶜ : Set (rootIntrinsicInterior r)) n ≅
      OriginalIntegralHomology.rootLocalHomology r x.val n :=
  originalRootLocalNeighborhoodProjectIso r x.val (rootIntrinsicInterior r)
    (rootIntrinsicInterior_isOpen r) x.property n

theorem intrinsicInteriorCanonicalLocalH0_isZero (r : Fin 12)
    (x : rootIntrinsicInterior r) : IsZero (integralLocalHomology 0 x) :=
  (originalCanonicalLocalH0_isZero r x.val).of_iso
    (intrinsicInteriorCanonicalLocalIso r x 0)

theorem intrinsicInteriorCanonicalLocalH1_isZero (r : Fin 12)
    (x : rootIntrinsicInterior r) : IsZero (integralLocalHomology 1 x) :=
  (originalCanonicalLocalH1_isZero r x.val).of_iso
    (intrinsicInteriorCanonicalLocalIso r x 1)

def rootInteriorOpenLocalFundamentalClass (r : Fin 12)
    (x : rootIntrinsicInterior r) : integralLocalHomology 2 x :=
  (intrinsicInteriorCanonicalLocalIso r x 2).inv.hom
    (rootInteriorLocalFundamentalClass r x.val x.property)

theorem rootInteriorOpenLocalFundamentalClass_maps (r : Fin 12)
    (x : rootIntrinsicInterior r) :
    (intrinsicInteriorCanonicalLocalIso r x 2).hom.hom
        (rootInteriorOpenLocalFundamentalClass r x) =
      rootInteriorLocalFundamentalClass r x.val x.property := by
  exact congrArg (fun f => f.hom (rootInteriorLocalFundamentalClass r x.val x.property))
    (intrinsicInteriorCanonicalLocalIso r x 2).inv_hom_id

theorem rootInteriorOpenLocalFundamentalClass_ne_zero_iff (r : Fin 12)
    (x : rootIntrinsicInterior r) :
    rootInteriorOpenLocalFundamentalClass r x ≠ 0 ↔
      rootInteriorLocalFundamentalClass r x.val x.property ≠ 0 := by
  constructor
  · intro h hz
    apply h
    simp [rootInteriorOpenLocalFundamentalClass, hz]
  · intro h hz
    apply h
    have he := congrArg (fun z =>
      (intrinsicInteriorCanonicalLocalIso r x 2).hom.hom z) hz
    simpa [rootInteriorOpenLocalFundamentalClass] using he

end RauzyN4.CanonicalLocalBridge
