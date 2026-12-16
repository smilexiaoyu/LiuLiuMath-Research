import RauzyN4.ConnectedReducedIntegerHomology
import RauzyN4.SingularLowDegreeSequence
import RauzyN4.R148ExteriorM0Gluing
import Mathlib.Topology.MetricSpace.Basic

/-!
Natural reduced integer singular H0 maps, and their vanishing under local
target-ball path merging.  The groups are the existing kernels of the
actual singular-homology augmentation.  The proof factors a continuous map
through one actual path component of its target; it asserts nothing in H1.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits Set
namespace RauzyN4.IntegerHomology
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Functoriality of the existing actual kernel map from
`SingularLowDegreeSequence`, without defining a second reduced-H0 model. -/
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

/-- The empty-space case is the empty coproduct in actual singular H0. -/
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

/-- Pairwise joining of images is enough: the source and the whole target
need not be path connected.  No continuous choice of joining paths occurs. -/
theorem reducedZeroMap_eq_zero_of_joined
    {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hjoined : ∀ a b : X, Joined (f a) (f b)) :
    reducedZeroMap f = 0 := by
  classical
  by_cases hX : Nonempty X
  · let a : X := Classical.choice hX
    let P : Set Y := pathComponent (f a)
    letI : PathConnectedSpace P :=
      isPathConnected_iff_pathConnectedSpace.mp
        (show IsPathConnected P from isPathConnected_pathComponent)
    let g : X ⟶ TopCat.of P := TopCat.ofHom
      ⟨fun b => ⟨f b, hjoined a b⟩, f.hom.continuous.subtype_mk _⟩
    let k : TopCat.of P ⟶ Y := inclusion Y P
    have hfactor : g ≫ k = f := by ext b; rfl
    rw [← hfactor, reducedZeroMap_comp]
    rw [(reducedZero_isZero_of_pathConnected (TopCat.of P)).eq_zero_of_tgt
      (reducedZeroMap g), zero_comp]
  · letI : IsEmpty X := not_nonempty_iff.mp hX
    exact (reducedZero_isZero_of_isEmpty X).eq_zero_of_src (reducedZeroMap f)

/-- The genuine continuous inclusion of two subspaces. -/
def setInclusion {X : Type} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion hAB, continuous_inclusion hAB⟩

theorem setInclusion_comp {X : Type} [TopologicalSpace X]
    {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    setInclusion hAB ≫ setInclusion hBC = setInclusion (hAB.trans hBC) := by
  ext a
  rfl

/-- Direct geometric-to-homological bridge for nested neighborhoods. -/
theorem reducedZero_inclusion_eq_zero_of_joinedIn
    {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (hmerge : ∀ a ∈ A, ∀ b ∈ A, JoinedIn B a b) :
    reducedZeroMap (setInclusion hAB) = 0 := by
  apply reducedZeroMap_eq_zero_of_joined
  intro a b
  exact (hmerge a a.property b b.property).joined_subtype

def sideBall {X : Type} [PseudoMetricSpace X] (O : Set X) (x : X) (r : ℝ) : Set X :=
  O ∩ Metric.ball x r

theorem sideBall_mono {X : Type} [PseudoMetricSpace X]
    (O : Set X) (x : X) {r s : ℝ} (hrs : r ≤ s) :
    sideBall O x r ⊆ sideBall O x s := by
  intro y hy
  exact ⟨hy.1, lt_of_lt_of_le hy.2 hrs⟩

/-- The path-merging property used by the established interior and exterior
M0 statements, expressed uniformly for a chosen side. -/
def sideM0At {X : Type} [PseudoMetricSpace X] (O : Set X) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a ∈ sideBall O x δ, ∀ b ∈ sideBall O x δ,
      JoinedIn (sideBall O x ε) a b

/-- Each target radius receives a smaller positive source radius whose
actual inclusion induces the zero map on reduced integer singular H0. -/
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

/-- Literal pro-zero condition for any positive decreasing radius system
cofinal at zero.  The bonding arrows are actual subspace inclusions. -/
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

/-- Adapter from the actual original-tile interior theorem. -/
theorem originalInteriorM0_sideM0At
    (hM0 : OriginalStopping.originalInteriorM0) (x : stablePlane)
    (hx : x ∈ planeTranslate 0) :
    sideM0At (interior (planeTranslate 0)) x := by
  intro ε hε
  obtain ⟨δ, hδ, hmerge⟩ := hM0 x hx ε hε
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb
  exact hmerge a b ha.1 hb.1 ha.2 hb.2

/-- Adapter from the actual exterior target-ball merging theorem. -/
theorem exteriorM0At_sideM0At {central : Z4} {x : stablePlane}
    (hM0 : R148ExteriorM0Gluing.exteriorM0At central x) :
    sideM0At ((planeTranslate central)ᶜ) x := by
  intro ε hε
  obtain ⟨δ, hδ, hmerge⟩ := hM0 ε hε
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb
  exact hmerge a b ha.1 hb.1 ha.2 hb.2

end RauzyN4.IntegerHomology
