import RauzyN4.R148QZReducedH0
import DifferentialGeometry.Topology.Homology.Coproduct

/-! The correctly labeled degree-zero kernel for a finite disjoint union.

The original singular H0 of the topological sigma type is identified by the
fixed coproduct isomorphism. Its separate component augmentations, with all
labels retained, have kernel the direct sum of the component reduced H0s.
This is not the kernel of the sum of the augmentations. In particular the
cross-component augmentation classes are not asserted to vanish.

The kernel of any actual component-preserving H0 map embeds in this labeled
kernel, without a connectedness assumption on any target component. This is
the direction needed for the image of a Mayer--Vietoris connecting map.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace RauzyN4.R148QZDisjointH0Kernel

open R148QZReducedH0

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {ι : Type} [Fintype ι]

section KernelCoordinates

variable (A B : ι → ModuleCat.{0} ℤ) (f : ∀ i, A i ⟶ B i)

private def kernelCoordinate (i : ι) : kernel (biproduct.map f) ⟶ kernel (f i) :=
  kernel.lift (f i) (kernel.ι (biproduct.map f) ≫ biproduct.π A i) (by
    rw [Category.assoc, ← biproduct.map_π, ← Category.assoc, kernel.condition, zero_comp])

@[reassoc (attr := simp)]
private theorem kernelCoordinate_ι (i : ι) :
    kernelCoordinate A B f i ≫ kernel.ι (f i) =
      kernel.ι (biproduct.map f) ≫ biproduct.π A i :=
  kernel.lift_ι _ _ _

private def familyKernelLift : (⨁ fun i => kernel (f i)) ⟶ kernel (biproduct.map f) :=
  kernel.lift (biproduct.map f) (biproduct.map (fun i => kernel.ι (f i))) (by
    apply biproduct.hom_ext
    intro i
    simp [Category.assoc])

@[reassoc (attr := simp)]
private theorem familyKernelLift_ι :
    familyKernelLift A B f ≫ kernel.ι (biproduct.map f) =
      biproduct.map (fun i => kernel.ι (f i)) :=
  kernel.lift_ι _ _ _

/-- The componentwise kernel decomposition, with the actual kernel arrows. -/
def familyKernelIso : (⨁ fun i => kernel (f i)) ≅ kernel (biproduct.map f) where
  hom := familyKernelLift A B f
  inv := biproduct.lift (kernelCoordinate A B f)
  hom_inv_id := by
    apply biproduct.hom_ext
    intro i
    apply (cancel_mono (kernel.ι (f i))).1
    simp [Category.assoc]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι (biproduct.map f))).1
    apply biproduct.hom_ext
    intro i
    simp [Category.assoc]

@[reassoc (attr := simp)]
theorem familyKernelIso_hom_ι :
    (familyKernelIso A B f).hom ≫ kernel.ι (biproduct.map f) =
      biproduct.map (fun i => kernel.ι (f i)) :=
  familyKernelLift_ι A B f

end KernelCoordinates

/-- The actual component-preserving continuous map of topological sums. -/
def sigmaMap {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i) :
    TopCat.of (Σ i, X i) ⟶ TopCat.of (Σ i, Y i) :=
  TopCat.ofHom ⟨fun x => ⟨x.1, f x.1 x.2⟩, by continuity⟩

@[reassoc (attr := simp)]
theorem sigmaι_sigmaMap {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i) (i : ι) :
    TopCat.sigmaι X i ≫ sigmaMap f = f i ≫ TopCat.sigmaι Y i := by
  ext x <;> rfl

/-- The original finite-coproduct H0 isomorphism, expressed as a biproduct. -/
def h0SigmaIso (X : ι → TopCat.{0}) :
    (⨁ fun i => homology (X i) 0) ≅ homology (TopCat.of (Σ i, X i)) 0 :=
  (biproduct.isoCoproduct (fun i => homology (X i) 0)) ≪≫
    DifferentialGeometry.Homology.singularHomologySigmaIso X coefficients 0

@[reassoc (attr := simp)]
theorem h0SigmaIso_ι_hom (X : ι → TopCat.{0}) (i : ι) :
    biproduct.ι (fun i => homology (X i) 0) i ≫ (h0SigmaIso X).hom =
      homologyMap (TopCat.sigmaι X i) 0 := by
  simp only [h0SigmaIso, Iso.trans_hom, biproduct.isoCoproduct_hom,
    biproduct.ι_desc_assoc]
  exact DifferentialGeometry.Homology.singularHomologySigmaIso_ι_hom X coefficients 0 i

@[reassoc]
theorem h0SigmaIso_naturality {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i) :
    biproduct.map (fun i => homologyMap (f i) 0) ≫ (h0SigmaIso Y).hom =
      (h0SigmaIso X).hom ≫ homologyMap (sigmaMap f) 0 := by
  apply biproduct.hom_ext'
  intro i
  simp only [biproduct.ι_map_assoc, h0SigmaIso_ι_hom, h0SigmaIso_ι_hom_assoc,
    ← homologyMap_comp, sigmaι_sigmaMap]

/-- Separate augmentations retain each side label. The codomain is a sum
of copies of Q/Z, not a single total augmentation. -/
def sigmaAugmentation (X : ι → TopCat.{0}) :
    homology (TopCat.of (Σ i, X i)) 0 ⟶ ⨁ fun _ : ι => coefficients :=
  (h0SigmaIso X).inv ≫ biproduct.map (fun i => pointAugmentation (X i))

@[reassoc]
theorem sigmaAugmentation_naturality {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i) :
    homologyMap (sigmaMap f) 0 ≫ sigmaAugmentation Y = sigmaAugmentation X := by
  apply (cancel_epi (h0SigmaIso X).hom).1
  calc
    (h0SigmaIso X).hom ≫ homologyMap (sigmaMap f) 0 ≫ sigmaAugmentation Y =
        biproduct.map (fun i => homologyMap (f i) 0) ≫
          (h0SigmaIso Y).hom ≫ sigmaAugmentation Y := by
      rw [h0SigmaIso_naturality_assoc]
    _ = biproduct.map (fun i => homologyMap (f i) 0) ≫
        biproduct.map (fun i => pointAugmentation (Y i)) := by
      simp [sigmaAugmentation, Category.assoc]
    _ = biproduct.map (fun i => pointAugmentation (X i)) := by
      apply biproduct.hom_ext'
      intro i
      simp [Category.assoc, pointAugmentation_naturality_assoc]
    _ = (h0SigmaIso X).hom ≫ sigmaAugmentation X := by
      simp [sigmaAugmentation, Category.assoc]

/-- The actual inclusion of the separate reduced H0 summands in H0 of the sum. -/
def sideReducedInclusion (X : ι → TopCat.{0}) :
    (⨁ fun i => reducedZero (X i)) ⟶ homology (TopCat.of (Σ i, X i)) 0 :=
  biproduct.map (fun i => kernel.ι (pointAugmentation (X i))) ≫ (h0SigmaIso X).hom

/-- The exact labeled kernel, with no connectedness assumption. -/
def sideReducedKernelIso (X : ι → TopCat.{0}) :
    (⨁ fun i => reducedZero (X i)) ≅ kernel (sigmaAugmentation X) :=
  (familyKernelIso (fun i => homology (X i) 0) (fun _ : ι => coefficients)
    (fun i => pointAugmentation (X i))) ≪≫
      kernel.mapIso (biproduct.map (fun i => pointAugmentation (X i)))
        (sigmaAugmentation X) (h0SigmaIso X) (Iso.refl _)
        (by simp [sigmaAugmentation, Category.assoc])

@[reassoc (attr := simp)]
theorem sideReducedKernelIso_hom_ι (X : ι → TopCat.{0}) :
    (sideReducedKernelIso X).hom ≫ kernel.ι (sigmaAugmentation X) =
      sideReducedInclusion X := by
  simp [sideReducedKernelIso, sideReducedInclusion, Category.assoc]

@[reassoc (attr := simp)]
theorem sideReducedKernelIso_inv_inclusion (X : ι → TopCat.{0}) :
    (sideReducedKernelIso X).inv ≫ sideReducedInclusion X =
      kernel.ι (sigmaAugmentation X) := by
  rw [← sideReducedKernelIso_hom_ι]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The side decomposition is natural for the specified continuous maps. -/
@[reassoc]
theorem sideReducedInclusion_naturality {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i) :
    biproduct.map (fun i => reducedZeroMap (f i)) ≫ sideReducedInclusion Y =
      sideReducedInclusion X ≫ homologyMap (sigmaMap f) 0 := by
  have h : biproduct.map (fun i => reducedZeroMap (f i)) ≫
        biproduct.map (fun i => kernel.ι (pointAugmentation (Y i))) =
      biproduct.map (fun i => kernel.ι (pointAugmentation (X i))) ≫
        biproduct.map (fun i => homologyMap (f i) 0) := by
    apply biproduct.hom_ext'
    intro i
    simp [Category.assoc, reducedZeroMap_ι]
  calc
    biproduct.map (fun i => reducedZeroMap (f i)) ≫ sideReducedInclusion Y =
        (biproduct.map (fun i => reducedZeroMap (f i)) ≫
          biproduct.map (fun i => kernel.ι (pointAugmentation (Y i)))) ≫
            (h0SigmaIso Y).hom := by simp only [sideReducedInclusion, Category.assoc]
    _ = (biproduct.map (fun i => kernel.ι (pointAugmentation (X i))) ≫
          biproduct.map (fun i => homologyMap (f i) 0)) ≫ (h0SigmaIso Y).hom :=
      congrArg (fun a => a ≫ (h0SigmaIso Y).hom) h
    _ = sideReducedInclusion X ≫ homologyMap (sigmaMap f) 0 := by
      simp only [sideReducedInclusion, Category.assoc, h0SigmaIso_naturality]

/-- A map landing in the separately augmented kernel factors through the
actual side-reduced summands. -/
def sideReducedLift {G : ModuleCat.{0} ℤ} (X : ι → TopCat.{0})
    (g : G ⟶ homology (TopCat.of (Σ i, X i)) 0)
    (hg : g ≫ sigmaAugmentation X = 0) : G ⟶ ⨁ fun i => reducedZero (X i) :=
  kernel.lift (sigmaAugmentation X) g hg ≫ (sideReducedKernelIso X).inv

@[reassoc (attr := simp)]
theorem sideReducedLift_inclusion {G : ModuleCat.{0} ℤ} (X : ι → TopCat.{0})
    (g : G ⟶ homology (TopCat.of (Σ i, X i)) 0)
    (hg : g ≫ sigmaAugmentation X = 0) :
    sideReducedLift X g hg ≫ sideReducedInclusion X = g := by
  simp [sideReducedLift, Category.assoc]

/-- The actual H0 kernel of any label-preserving map embeds in the separate
side-reduced kernel. Target sides need not be connected. -/
def homologyKernelToSideReduced {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i) :
    kernel (homologyMap (sigmaMap f) 0) ⟶ ⨁ fun i => reducedZero (X i) :=
  sideReducedLift X (kernel.ι (homologyMap (sigmaMap f) 0)) (by
    rw [← sigmaAugmentation_naturality f, ← Category.assoc, kernel.condition, zero_comp])

@[reassoc (attr := simp)]
theorem homologyKernelToSideReduced_inclusion {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i) :
    homologyKernelToSideReduced f ≫ sideReducedInclusion X =
      kernel.ι (homologyMap (sigmaMap f) 0) :=
  sideReducedLift_inclusion _ _ _

/-- Sidewise reduced-H0 zero maps kill every map in the labeled kernel.
This makes no assertion about the full reduced H0 of the disjoint union. -/
theorem comp_homologyMap_eq_zero_of_sidewise_zero
    {G : ModuleCat.{0} ℤ} {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, reducedZeroMap (f i) = 0)
    (g : G ⟶ homology (TopCat.of (Σ i, X i)) 0)
    (hg : g ≫ sigmaAugmentation X = 0) : g ≫ homologyMap (sigmaMap f) 0 = 0 := by
  have hf' : biproduct.map (fun i => reducedZeroMap (f i)) = 0 := by
    apply biproduct.hom_ext'
    intro i
    simp [hf]
  rw [← sideReducedLift_inclusion X g hg, Category.assoc,
    ← sideReducedInclusion_naturality, hf', zero_comp, comp_zero]

/-- The exact input supplied by an MV image: vanishing in the actual H0
of another label-preserving target implies the separate augmentation vanishes. -/
theorem comp_homologyMap_eq_zero_of_target_zero
    {G : ModuleCat.{0} ℤ} {X Y Ω : ι → TopCat.{0}}
    (f : ∀ i, X i ⟶ Y i) (q : ∀ i, X i ⟶ Ω i)
    (hf : ∀ i, reducedZeroMap (f i) = 0)
    (g : G ⟶ homology (TopCat.of (Σ i, X i)) 0)
    (hg : g ≫ homologyMap (sigmaMap q) 0 = 0) :
    g ≫ homologyMap (sigmaMap f) 0 = 0 := by
  apply comp_homologyMap_eq_zero_of_sidewise_zero f hf g
  rw [← sigmaAugmentation_naturality q, ← Category.assoc, hg, zero_comp]

end RauzyN4.R148QZDisjointH0Kernel
