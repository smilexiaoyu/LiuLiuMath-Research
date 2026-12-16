import RauzyN4.SingularRelativeHomology
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Low degrees of actual relative INTEGER singular homology.
Reduced H0 is the kernel of the actual map to a point, followed by
H0(point;Z) = Z. No path-connectedness of the subspace is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace RauzyN4.IntegerHomology
set_option maxHeartbeats 4000000

abbrev homologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    homology X n ⟶ homology Y n := HomologicalComplex.homologyMap (chains.map f) n

@[simp] theorem homologyMap_id (X : TopCat.{0}) (n : ℕ) :
    homologyMap (𝟙 X) n = 𝟙 (homology X n) := by simp [homologyMap]

@[simp] theorem homologyMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    homologyMap (f ≫ g) n = homologyMap f n ≫ homologyMap g n := by
  simp [homologyMap, HomologicalComplex.homologyMap_comp]

def toPoint (X : TopCat.{0}) : X ⟶ TopCat.of Unit :=
  TopCat.ofHom (ContinuousMap.const _ ())

@[simp] theorem comp_toPoint {X Y : TopCat.{0}} (f : X ⟶ Y) :
    f ≫ toPoint Y = toPoint X := by ext

/-- The homology map of the ACTUAL unique map to the point is invertible. -/
instance toPoint_homology_isIso (X : TopCat.{0}) [ContractibleSpace X] (n : ℕ) :
    IsIso (homologyMap (toPoint X) n) := by
  let e := Classical.choice (ContractibleSpace.hequiv_unit X)
  have he : TopCat.ofHom e.toFun = toPoint X := by
    ext x
  rw [← he]
  exact (IntegralSingular.homotopyEquivIso e n).isIso_hom

/-- Canonical reduced-H0 augmentation through the actual terminal map. -/
def pointAugmentation (X : TopCat.{0}) : homology X 0 ⟶ coefficients :=
  homologyMap (toPoint X) 0 ≫ (zeroIso (TopCat.of Unit)).hom

@[reassoc] theorem pointAugmentation_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    homologyMap f 0 ≫ pointAugmentation Y = pointAugmentation X := by
  simp only [pointAugmentation, ← Category.assoc, ← homologyMap_comp, comp_toPoint]

instance pointAugmentation_isIso (X : TopCat.{0}) [ContractibleSpace X] :
    IsIso (pointAugmentation X) := by unfold pointAugmentation; infer_instance

def pointAugmentationIso (X : TopCat.{0}) [ContractibleSpace X] :
    homology X 0 ≅ coefficients := asIso (pointAugmentation X)

/-- Reduced zero homology of the ACTUAL space, with its actual augmentation. -/
abbrev reducedZero (X : TopCat.{0}) : ModuleCat.{0} ℤ := kernel (pointAugmentation X)

instance toPoint_homology_epi (X : TopCat.{0}) [Nonempty X] (n : ℕ) :
    Epi (homologyMap (toPoint X) n) := by
  let a : TopCat.of Unit ⟶ X := TopCat.ofHom (ContinuousMap.const _ (Classical.arbitrary X))
  have ha : a ≫ toPoint X = 𝟙 (TopCat.of Unit) := by ext
  refine ⟨fun {Z} f g h => ?_⟩
  have hh := congrArg (fun z => homologyMap a n ≫ z) h
  simpa only [← Category.assoc, ← homologyMap_comp, ha, homologyMap_id,
    Category.id_comp] using hh

instance pointAugmentation_epi (X : TopCat.{0}) [Nonempty X] :
    Epi (pointAugmentation X) := by unfold pointAugmentation; infer_instance

theorem inclusion_H0_epi (X : TopCat.{0}) [ContractibleSpace X] (A : Set X)
    [Nonempty A] : Epi (homologyMap (inclusion X A) 0) := by
  have h : Epi (homologyMap (inclusion X A) 0 ≫ pointAugmentation X) := by
    rw [pointAugmentation_naturality]
    infer_instance
  have h' : Epi ((homologyMap (inclusion X A) 0 ≫ pointAugmentation X) ≫
      inv (pointAugmentation X)) := inferInstance
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using h'

/-- Degree zero is handled separately, using nonemptiness, not a false
extension of the positive-degree dimension-shift formula to n=0. -/
theorem relative_zero_isZero (X : TopCat.{0}) [ContractibleSpace X]
    (A : Set X) [Nonempty A] : IsZero (relativeHomology X A 0) := by
  have hs := pairSequence_shortExact X A
  exact (hs.exactAt_X₃ 0 (inclusion_H0_epi X A) (fun j hj => by simp at hj)).isZero_homology

/-- The degree-one connecting map identifies relative H1 with the kernel
of H0(A) -> H0(X), even when A is not path connected or is empty. -/
def relativeOneKernelIso (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) :
    relativeHomology X A 1 ≅ kernel (homologyMap (inclusion X A) 0) := by
  have hs := pairSequence_shortExact X A
  letI : Mono (connecting X A 0) := hs.mono_δ 1 0 (by simp) (positive_isZero X 1 (by decide))
  let S := ShortComplex.mk (connecting X A 0) (homologyMap (inclusion X A) 0)
    (hs.δ_comp 1 0 (by simp))
  have hS : S.Exact := hs.homology_exact₁ 1 0 (by simp)
  exact hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

/-- Actual relative H1 is the REDUCED H0 of the subspace, not H0(A). -/
def relativeOneReducedIso (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) :
    relativeHomology X A 1 ≅ reducedZero (TopCat.of A) :=
  relativeOneKernelIso X A ≪≫
    kernel.mapIso (homologyMap (inclusion X A) 0) (pointAugmentation (TopCat.of A))
      (Iso.refl _) (pointAugmentationIso X)
      (by simpa only [pointAugmentationIso, asIso_hom, Iso.refl_hom, Category.id_comp]
        using pointAugmentation_naturality (inclusion X A))

end RauzyN4.IntegerHomology
