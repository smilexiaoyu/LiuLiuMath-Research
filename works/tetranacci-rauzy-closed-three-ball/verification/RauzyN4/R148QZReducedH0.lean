import RauzyN4.R148QZHomotopy
import RauzyN4.R148OriginalSideHomology

/-! Actual reduced singular H0 with Q/Z coefficients.

The chain functor here has coefficient object `ModuleCat.of ℤ QZ`.
Its augmentation kernel is not integer homology renamed, nor the QZ
cohomology of the preceding files.  All bonding arrows are induced by
the existing actual continuous subspace inclusions.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Simplicial

namespace RauzyN4.R148QZReducedH0

open R148InjectiveCogenerator
open IntegerHomology (setInclusion sideBall sideBall_mono sideM0At)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

/- The degree-zero augmentation comparison works for every integer-module
coefficient.  In particular it does not use the false QZ analogue of
"every surjective integer endomorphism is injective". -/

private theorem simplex_cyclesZeroIso_inv (R : ModuleCat.{0} ℤ)
    (X : SSet.{0}) (x : X _⦋0⦌) :
    X.ιChainComplex x ≫ (X.chainComplex R).cycles₀Iso.inv =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
  apply (cancel_mono ((X.chainComplex R).iCycles 0)).1
  simp [Category.assoc, ChainComplex.cycles₀Iso]

/-- Naturality of the genuine degree-zero augmentation, checked on all
zero-simplex summands of the actual singular-chain coproduct. -/
private theorem sset_augmentation_naturality (R : ModuleCat.{0} ℤ)
    {X Y : SSet.{0}} (f : X ⟶ Y) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).1
  apply (cancel_epi ((X.chainComplex R).cycles₀Iso.inv)).1
  apply SSet.chainComplex_hom_ext
  intro x
  simp only [← Category.assoc, simplex_cyclesZeroIso_inv]
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    SSet.ι_chainComplexMap_f,
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

/-- The same augmentation square on the full singular complexes. -/
theorem singular_augmentation_naturality (R : ModuleCat.{0} ℤ)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    HomologicalComplex.homologyMap
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map f) 0 ≫
      Y.singularHomology₀ε R = X.singularHomology₀ε R :=
  sset_augmentation_naturality R (TopCat.toSSet.map f)

/-- The coefficient object really is the rational circle. -/
abbrev coefficients : ModuleCat.{0} ℤ := ModuleCat.of ℤ QZ

/-- All singular chains with QZ coefficients. -/
def chains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coefficients

abbrev homology (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ :=
  (chains.obj X).homology n

abbrev homologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    homology X n ⟶ homology Y n :=
  HomologicalComplex.homologyMap (chains.map f) n

@[simp] theorem homologyMap_id (X : TopCat.{0}) (n : ℕ) :
    homologyMap (𝟙 X) n = 𝟙 (homology X n) := by
  simp [homologyMap]

@[simp] theorem homologyMap_comp {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    homologyMap (f ≫ g) n = homologyMap f n ≫ homologyMap g n := by
  simp [homologyMap, HomologicalComplex.homologyMap_comp]

/-- Canonical augmentation through the same actual terminal map used in
the integer theory, now on genuinely QZ-valued singular chains. -/
def pointAugmentation (X : TopCat.{0}) : homology X 0 ⟶ coefficients :=
  homologyMap (IntegerHomology.toPoint X) 0 ≫
    (TopCat.of Unit).singularHomology₀ε coefficients

@[reassoc] theorem pointAugmentation_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    homologyMap f 0 ≫ pointAugmentation Y = pointAugmentation X := by
  simp only [pointAugmentation, ← Category.assoc, ← homologyMap_comp,
    IntegerHomology.comp_toPoint]

/-- The actual terminal-map augmentation is the library's canonical
augmentation, for the actual QZ coefficient object. -/
theorem pointAugmentation_eq_singularAugmentation (X : TopCat.{0}) :
    pointAugmentation X = X.singularHomology₀ε coefficients :=
  singular_augmentation_naturality coefficients (IntegerHomology.toPoint X)

instance pointAugmentation_isIso_of_pathConnected
    (X : TopCat.{0}) [PathConnectedSpace X] : IsIso (pointAugmentation X) := by
  rw [pointAugmentation_eq_singularAugmentation]
  infer_instance

/-- The actual QZ reduced H0 object is the augmentation kernel. -/
abbrev reducedZero (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  kernel (pointAugmentation X)

theorem reducedZero_isZero_of_pathConnected
    (X : TopCat.{0}) [PathConnectedSpace X] : IsZero (reducedZero X) :=
  isZero_kernel_of_mono (pointAugmentation X)

/-- Every continuous map induces its actual map on augmentation kernels. -/
def reducedZeroMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    reducedZero X ⟶ reducedZero Y :=
  kernel.map (pointAugmentation X) (pointAugmentation Y) (homologyMap f 0)
    (𝟙 coefficients) (by rw [Category.comp_id, pointAugmentation_naturality])

@[reassoc (attr := simp)] theorem reducedZeroMap_ι
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    reducedZeroMap f ≫ kernel.ι (pointAugmentation Y) =
      kernel.ι (pointAugmentation X) ≫ homologyMap f 0 :=
  kernel.lift_ι _ _ _

@[simp] theorem reducedZeroMap_id (X : TopCat.{0}) :
    reducedZeroMap (𝟙 X) = 𝟙 (reducedZero X) := by
  apply (cancel_mono (kernel.ι (pointAugmentation X))).1
  simp

@[simp] theorem reducedZeroMap_comp {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    reducedZeroMap (f ≫ g) = reducedZeroMap f ≫ reducedZeroMap g := by
  apply (cancel_mono (kernel.ι (pointAugmentation Z))).1
  simp [Category.assoc]

def reducedZeroFunctor : TopCat.{0} ⥤ ModuleCat.{0} ℤ where
  obj := reducedZero
  map := reducedZeroMap
  map_id := reducedZeroMap_id
  map_comp := reducedZeroMap_comp

theorem homologyZero_isZero_of_isEmpty (X : TopCat.{0}) [IsEmpty X] :
    IsZero (homology X 0) := by
  have hz : IsZero (∐ (fun _ : ZerothHomotopy X => coefficients)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    intro c
    induction c using ZerothHomotopy.rec with
    | mk a => exact isEmptyElim a
  exact hz.of_iso (X.singularHomology₀Iso coefficients)

theorem reducedZero_isZero_of_isEmpty (X : TopCat.{0}) [IsEmpty X] :
    IsZero (reducedZero X) :=
  IsZero.of_mono (kernel.ι (pointAugmentation X))
    (homologyZero_isZero_of_isEmpty X)

/-- Factor through the one actual path component containing all images.
No continuous choice of paths is used. -/
theorem reducedZeroMap_eq_zero_of_joined
    {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hjoined : ∀ a b : X, Joined (f a) (f b)) : reducedZeroMap f = 0 := by
  classical
  by_cases hX : Nonempty X
  · let a : X := Classical.choice hX
    let P : Set Y := pathComponent (f a)
    letI : PathConnectedSpace P :=
      isPathConnected_iff_pathConnectedSpace.mp
        (show IsPathConnected P from isPathConnected_pathComponent)
    let g : X ⟶ TopCat.of P := TopCat.ofHom
      ⟨fun b => ⟨f b, hjoined a b⟩, f.hom.continuous.subtype_mk _⟩
    let k : TopCat.of P ⟶ Y := IntegerHomology.inclusion Y P
    have hfactor : g ≫ k = f := by ext b; rfl
    rw [← hfactor, reducedZeroMap_comp]
    rw [(reducedZero_isZero_of_pathConnected (TopCat.of P)).eq_zero_of_tgt
      (reducedZeroMap g), zero_comp]
  · letI : IsEmpty X := not_nonempty_iff.mp hX
    exact (reducedZero_isZero_of_isEmpty X).eq_zero_of_src (reducedZeroMap f)

theorem reducedZero_inclusion_eq_zero_of_joinedIn
    {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (hmerge : ∀ a ∈ A, ∀ b ∈ A, JoinedIn B a b) :
    reducedZeroMap (setInclusion hAB) = 0 := by
  apply reducedZeroMap_eq_zero_of_joined
  intro a b
  exact (hmerge a a.property b b.property).joined_subtype

/-- M0 kills the actual QZ reduced-H0 inclusion from a smaller side ball. -/
theorem sideM0_reducedZero_map_zero
    {X : Type} [PseudoMetricSpace X] {O : Set X} {x : X}
    (hM0 : sideM0At O x) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ (_ : 0 < δ), ∃ hδε : δ ≤ ε,
      reducedZeroMap (setInclusion (sideBall_mono O x hδε)) = 0 := by
  obtain ⟨δ, hδ, hmerge⟩ := hM0 ε hε
  refine ⟨min ε δ, lt_min hε hδ, min_le_left _ _, ?_⟩
  apply reducedZero_inclusion_eq_zero_of_joinedIn
  intro a ha b hb
  exact hmerge a (sideBall_mono O x (min_le_right ε δ) ha)
    b (sideBall_mono O x (min_le_right ε δ) hb)

/-- Pro-zero for any positive decreasing radius sequence cofinal at zero. -/
theorem sideM0_reducedZero_proZero
    {X : Type} [PseudoMetricSpace X] {O : Set X} {x : X}
    (hM0 : sideM0At O x) (r : ℕ → ℝ)
    (hpos : ∀ n, 0 < r n) (hanti : Antitone r)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, r k ≤ δ) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (sideBall_mono O x (hanti hnm))) = 0 := by
  intro n
  obtain ⟨δ, hδ, hmerge⟩ := hM0 (r n) (hpos n)
  obtain ⟨k, hk⟩ := hsmall δ hδ
  refine ⟨max n k, le_max_left _ _, ?_⟩
  apply reducedZero_inclusion_eq_zero_of_joinedIn
  intro a ha b hb
  have hbound : r (max n k) ≤ δ := (hanti (le_max_right n k)).trans hk
  exact hmerge a (sideBall_mono O x hbound ha) b (sideBall_mono O x hbound hb)

/-- One source radius simultaneously kills both specified side maps. -/
theorem twoSideM0_reducedZero_proZero
    {X : Type} [PseudoMetricSpace X] {O₁ O₂ : Set X} {x : X}
    (hM₁ : sideM0At O₁ x) (hM₂ : sideM0At O₂ x) (r : ℕ → ℝ)
    (hpos : ∀ n, 0 < r n) (hanti : Antitone r)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, r k ≤ δ) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (sideBall_mono O₁ x (hanti hnm))) = 0 ∧
      reducedZeroMap (setInclusion (sideBall_mono O₂ x (hanti hnm))) = 0 := by
  intro n
  obtain ⟨δ₁, hδ₁, hmerge₁⟩ := hM₁ (r n) (hpos n)
  obtain ⟨δ₂, hδ₂, hmerge₂⟩ := hM₂ (r n) (hpos n)
  obtain ⟨k, hk⟩ := hsmall (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hbound : r (max n k) ≤ min δ₁ δ₂ := (hanti (le_max_right n k)).trans hk
  refine ⟨max n k, le_max_left _ _, ?_, ?_⟩
  · apply reducedZero_inclusion_eq_zero_of_joinedIn
    intro a ha b hb
    exact hmerge₁ a (sideBall_mono O₁ x (hbound.trans (min_le_left _ _)) ha)
      b (sideBall_mono O₁ x (hbound.trans (min_le_left _ _)) hb)
  · apply reducedZero_inclusion_eq_zero_of_joinedIn
    intro a ha b hb
    exact hmerge₂ a (sideBall_mono O₂ x (hbound.trans (min_le_right _ _)) ha)
      b (sideBall_mono O₂ x (hbound.trans (min_le_right _ _)) hb)

theorem interior_reducedZero_map_zero (x : stablePlane)
    (hx : x ∈ planeTranslate 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ (_ : 0 < δ), ∃ hδε : δ ≤ ε,
      reducedZeroMap (setInclusion
        (sideBall_mono (interior (planeTranslate 0)) x hδε)) = 0 :=
  sideM0_reducedZero_map_zero
    (IntegerHomology.originalInteriorM0_sideM0At
      R148TwoSidedM0.original_two_sided_M0.1 x hx) ε hε

theorem exterior_reducedZero_map_zero (x : stablePlane)
    (hx : x ∈ planeTranslate 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, ∃ (_ : 0 < δ), ∃ hδε : δ ≤ ε,
      reducedZeroMap (setInclusion
        (sideBall_mono ((planeTranslate 0)ᶜ) x hδε)) = 0 :=
  sideM0_reducedZero_map_zero
    (IntegerHomology.exteriorM0At_sideM0At
      (R148TwoSidedM0.original_two_sided_M0.2 x hx)) ε hε

/-- The actual two sides at each actual boundary point, with the accepted
puncture-exhaustion radii and a common later index for both bonding maps. -/
theorem boundary_two_sided_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (sideBall_mono
        (interior (planeTranslate 0)) p.val
        (BoundaryPunctureExhaustion.εn_antitone hnm))) = 0 ∧
      reducedZeroMap (setInclusion (sideBall_mono
        ((planeTranslate 0)ᶜ) p.val
        (BoundaryPunctureExhaustion.εn_antitone hnm))) = 0 := by
  have hp : p.val ∈ planeTranslate 0 :=
    (planeTranslate_isClosed 0).frontier_subset p.property
  exact twoSideM0_reducedZero_proZero
    (IntegerHomology.originalInteriorM0_sideM0At
      R148TwoSidedM0.original_two_sided_M0.1 p.val hp)
    (IntegerHomology.exteriorM0At_sideM0At
      (R148TwoSidedM0.original_two_sided_M0.2 p.val hp))
    BoundaryPunctureExhaustion.εn BoundaryPunctureExhaustion.εn_pos
    BoundaryPunctureExhaustion.εn_antitone
    R148OriginalSideHomology.exhaustion_radius_small

theorem boundary_interior_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (sideBall_mono
        (interior (planeTranslate 0)) p.val
        (BoundaryPunctureExhaustion.εn_antitone hnm))) = 0 := by
  intro n
  obtain ⟨m, hnm, hi, _⟩ := boundary_two_sided_reducedZero_proZero p n
  exact ⟨m, hnm, hi⟩

theorem boundary_exterior_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (setInclusion (sideBall_mono
        ((planeTranslate 0)ᶜ) p.val
        (BoundaryPunctureExhaustion.εn_antitone hnm))) = 0 := by
  intro n
  obtain ⟨m, hnm, _, ho⟩ := boundary_two_sided_reducedZero_proZero p n
  exact ⟨m, hnm, ho⟩

end RauzyN4.R148QZReducedH0
