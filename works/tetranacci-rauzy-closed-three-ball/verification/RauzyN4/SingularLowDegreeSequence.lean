import RauzyN4.SingularRelativeLowDegrees
import RauzyN4.SingularRelativeNaturality

/-! The low-degree isomorphism preserves the ACTUAL connecting map.
A point of A supplies a section of the augmentation, so the sequence
0 -> H1(X,A;Z) -> H0(A;Z) -> Z -> 0 splits for contractible X. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace RauzyN4.IntegerHomology
set_option maxHeartbeats 4000000

@[reassoc (attr := simp)] theorem relativeOneKernelIso_hom_ι
    (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) :
    (relativeOneKernelIso X A).hom ≫ kernel.ι (homologyMap (inclusion X A) 0) =
      connecting X A 0 := by
  exact (limit.isLimit _).fac _ WalkingParallelPair.zero

@[reassoc (attr := simp)] theorem relativeOneReducedIso_hom_ι
    (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) :
    (relativeOneReducedIso X A).hom ≫ kernel.ι (pointAugmentation (TopCat.of A)) =
      connecting X A 0 := by
  dsimp only [relativeOneReducedIso, Iso.trans_hom, kernel.mapIso, kernel.map]
  rw [Category.assoc, kernel.lift_ι, Iso.refl_hom, Category.comp_id,
    relativeOneKernelIso_hom_ι]

/-- An actual point, not a path-connectedness assumption, gives this section. -/
def pointSection (X : TopCat.{0}) (a : X) : coefficients ⟶ homology X 0 :=
  (zeroIso (TopCat.of Unit)).inv ≫
    homologyMap (TopCat.ofHom (ContinuousMap.const Unit a)) 0

@[reassoc (attr := simp)] theorem pointSection_augmentation (X : TopCat.{0}) (a : X) :
    pointSection X a ≫ pointAugmentation X = 𝟙 coefficients := by
  have h : TopCat.ofHom (ContinuousMap.const Unit a) ≫ toPoint X =
      𝟙 (TopCat.of Unit) := by ext
  simp only [pointSection, pointAugmentation, Category.assoc]
  rw [← Category.assoc (homologyMap _ 0), ← homologyMap_comp, h,
    homologyMap_id, Category.id_comp, Iso.inv_hom_id]

/-- The full low-degree augmented sequence uses the original connecting map. -/
def lowSequence (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) :
    ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (connecting X A 0) (pointAugmentation (TopCat.of A)) (by
    rw [← relativeOneReducedIso_hom_ι X A, Category.assoc, kernel.condition, comp_zero])

theorem lowSequence_exact (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) :
    (lowSequence X A).Exact := by
  apply ShortComplex.exact_of_f_is_kernel
  exact IsKernel.isoKernel (pointAugmentation (TopCat.of A)) (connecting X A 0)
    (kernelIsKernel _) (relativeOneReducedIso X A) (relativeOneReducedIso_hom_ι X A)

theorem lowSequence_shortExact (X : TopCat.{0}) [ContractibleSpace X] (A : Set X)
    [Nonempty A] : (lowSequence X A).ShortExact where
  exact := lowSequence_exact X A
  mono_f := (pairSequence_shortExact X A).mono_δ 1 0 (by simp)
    (positive_isZero X 1 (by decide))
  epi_g := by change Epi (pointAugmentation (TopCat.of A)); infer_instance

def lowSequenceSplitting (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) (a : A) :
    (lowSequence X A).Splitting :=
  ShortComplex.Splitting.ofExactOfSection (lowSequence X A)
    (lowSequence_exact X A) (pointSection (TopCat.of A) a)
    (pointSection_augmentation (TopCat.of A) a)
    ((pairSequence_shortExact X A).mono_δ 1 0 (by simp)
      (positive_isZero X 1 (by decide)))

/-- Matrix inverse identities of a split exact sequence. -/
def splittingBiprodIso {S : ShortComplex (ModuleCat.{0} ℤ)} (s : S.Splitting) :
    S.X₂ ≅ S.X₁ ⊞ S.X₃ where
  hom := biprod.lift s.r S.g
  inv := biprod.desc S.f s.s
  hom_inv_id := by rw [biprod.lift_desc]; exact s.id
  inv_hom_id := by
    apply biprod.hom_ext
    · apply biprod.hom_ext' <;> simp [Category.assoc, s.f_r, s.s_g, s.s_r, S.zero]
    · apply biprod.hom_ext' <;> simp [Category.assoc, s.f_r, s.s_g, s.s_r, S.zero]

/-- The splitting gives an actual direct-sum isomorphism, not a rank identity. -/
def lowSequenceBiprodIso (X : TopCat.{0}) [ContractibleSpace X] (A : Set X) (a : A) :
    homology (TopCat.of A) 0 ≅ relativeHomology X A 1 ⊞ coefficients :=
  splittingBiprodIso (lowSequenceSplitting X A a)

def reducedZeroMap {X Y : TopCat.{0}} (f : X ⟶ Y) : reducedZero X ⟶ reducedZero Y :=
  kernel.map (pointAugmentation X) (pointAugmentation Y) (homologyMap f 0)
    (𝟙 coefficients) (by rw [Category.comp_id, pointAugmentation_naturality])

@[reassoc (attr := simp)] theorem reducedZeroMap_ι {X Y : TopCat.{0}} (f : X ⟶ Y) :
    reducedZeroMap f ≫ kernel.ι (pointAugmentation Y) =
      kernel.ι (pointAugmentation X) ≫ homologyMap f 0 :=
  kernel.lift_ι _ _ _

/-- Relative H1 and reduced H0 commute with every continuous map of pairs. -/
@[reassoc] theorem relativeOneReducedIso_naturality {X Y : TopCat.{0}}
    [ContractibleSpace X] [ContractibleSpace Y] {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    relativeHomologyMap f hf 1 ≫ (relativeOneReducedIso Y B).hom =
      (relativeOneReducedIso X A).hom ≫ reducedZeroMap (subspaceMap f hf) := by
  apply (cancel_mono (kernel.ι (pointAugmentation (TopCat.of B)))).1
  rw [Category.assoc, relativeOneReducedIso_hom_ι, Category.assoc,
    reducedZeroMap_ι, ← Category.assoc, relativeOneReducedIso_hom_ι]
  exact connecting_naturality f hf 0

end RauzyN4.IntegerHomology
