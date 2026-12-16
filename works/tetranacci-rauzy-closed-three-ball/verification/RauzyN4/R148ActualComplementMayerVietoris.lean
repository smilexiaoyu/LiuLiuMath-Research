import RauzyN4.R148ActualSphereQZH0
import RauzyN4.R148QZOpenMayerVietoris
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homeomorph.Lemmas

/-!
Actual Mayer--Vietoris data for the open complements of the compact sphere
stages.

For a boundary point `p` and index `n`, the actual open complement is the
literal subtype `W p n = (sphereClosedStage p n)ᶜ`.  The accepted sphere chart
identifies its second cover member with the ordinary metric ball in the
actual stable plane.  Convexity of that ball gives the Q/Z positive-H1
vanishing of the window.  The first cover member is left conditional: this
file does not claim a global omega H1 vanishing theorem.

The final comparison theorem records the exact missing input for an H1 bonding
map to vanish.  Mayer--Vietoris naturality reduces it to the reduced-H0 map
on the full intersection.  The accepted two-sided side H0 pro-zero statement
supplies the two side maps after the literal decomposition of the
intersection, but this file does not silently identify their direct sum with
the full intersection reduced H0: the cross-side augmentation class remains
an explicit later bridge obligation.

No boundary-sphere recognition, Poincare duality, path count, puncture H1,
or local H2 conclusion is made here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Topology
open DifferentialGeometry.Homology DifferentialGeometry.Topology

namespace RauzyN4.R148ActualComplementMayerVietoris

open BoundaryPunctureExhaustion
open R148ActualSphereCompactification R148ActualSphereSides
open R148ActualSphereQZH0
open R148QZReducedH0 R148QZOpenMayerVietoris
open IntegerHomology (setInclusion)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-! ## The literal open complements and their cover -/

/-- The actual open complement of the compact stage `An p n` in `S³`. -/
abbrev actualWSet (p : BoundarySpace) (n : ℕ) : Set SphereThree :=
  (sphereClosedStage p n)ᶜ

abbrev actualW (p : BoundarySpace) (n : ℕ) : Type := actualWSet p n

abbrev actualWTop (p : BoundarySpace) (n : ℕ) : TopCat.{0} :=
  TopCat.of (actualW p n)

/-- The two cover members as subsets of the actual open complement. -/
def omegaInW (p : BoundarySpace) (n : ℕ) : Set (actualW p n) :=
  Subtype.val ⁻¹' omega

def windowInW (p : BoundarySpace) (n : ℕ) : Set (actualW p n) :=
  Subtype.val ⁻¹' window p n

theorem omega_subset_actualW (p : BoundarySpace) (n : ℕ) :
    omega ⊆ actualWSet p n := by
  intro x hx
  change x ∈ (sphereClosedStage p n)ᶜ
  rw [complement_closedStage p n]
  exact Or.inl hx

theorem window_subset_actualW (p : BoundarySpace) (n : ℕ) :
    window p n ⊆ actualWSet p n := by
  intro x hx
  change x ∈ (sphereClosedStage p n)ᶜ
  rw [complement_closedStage p n]
  exact Or.inr hx

theorem omegaInW_isOpen (p : BoundarySpace) (n : ℕ) :
    IsOpen (omegaInW p n) := by
  exact omega_isOpen.preimage continuous_subtype_val

theorem windowInW_isOpen (p : BoundarySpace) (n : ℕ) :
    IsOpen (windowInW p n) := by
  exact (window_isOpen p n).preimage continuous_subtype_val

theorem actualW_cover (p : BoundarySpace) (n : ℕ) :
    ∀ x : actualW p n, x ∈ omegaInW p n ∨ x ∈ windowInW p n := by
  intro x
  have hx : (x : SphereThree) ∈ omega ∪ window p n := by
    rw [← complement_closedStage p n]
    exact x.property
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx

/-- The ambient form of the cover intersection, retaining both actual sides. -/
theorem omega_inter_window_eq_side_union (p : BoundarySpace) (n : ℕ) :
    omega ∩ window p n =
      (inside ∩ window p n) ∪ (outside ∩ window p n) := by
  rw [omega_eq_inside_union_outside]
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    rcases hx with hx | hx
    · exact Or.inl ⟨hx, hw⟩
    · exact Or.inr ⟨hx, hw⟩
  · rintro (⟨hx, hw⟩ | ⟨hx, hw⟩)
    · exact ⟨Or.inl hx, hw⟩
    · exact ⟨Or.inr hx, hw⟩

theorem side_window_disjoint (p : BoundarySpace) (n : ℕ) :
    Disjoint (inside ∩ window p n) (outside ∩ window p n) := by
  rw [disjoint_left]
  intro x hx hy
  exact inside_disjoint_outside.le_bot ⟨hx.1, hy.1⟩

def insideWindowInW (p : BoundarySpace) (n : ℕ) : Set (actualW p n) :=
  Subtype.val ⁻¹' (inside ∩ window p n)

def outsideWindowInW (p : BoundarySpace) (n : ℕ) : Set (actualW p n) :=
  Subtype.val ⁻¹' (outside ∩ window p n)

theorem omegaInW_inter_windowInW_eq_side_union (p : BoundarySpace) (n : ℕ) :
    omegaInW p n ∩ windowInW p n =
      insideWindowInW p n ∪ outsideWindowInW p n := by
  ext x
  change ((x : SphereThree) ∈ omega ∧ (x : SphereThree) ∈ window p n) ↔
    ((x : SphereThree) ∈ inside ∩ window p n ∨
      (x : SphereThree) ∈ outside ∩ window p n)
  have h := Set.ext_iff.mp (omega_inter_window_eq_side_union p n) (x : SphereThree)
  simpa only [Set.mem_inter_iff, Set.mem_union] using h

theorem insideWindowInW_disjoint_outsideWindowInW (p : BoundarySpace) (n : ℕ) :
    Disjoint (insideWindowInW p n) (outsideWindowInW p n) := by
  rw [disjoint_left]
  intro x hx hy
  change (x : SphereThree) ∈ inside ∩ window p n at hx
  change (x : SphereThree) ∈ outside ∩ window p n at hy
  exact inside_disjoint_outside.le_bot ⟨hx.1, hy.1⟩

/-! ## The chart and the window H1 vanishing -/

private def planeSubmodule : Submodule ℝ R4 where
  carrier := stablePlane
  zero_mem' := by simp [stablePlane, total]
  add_mem' := by
    intro x y hx hy
    change total x = 0 at hx
    change total y = 0 at hy
    change total (x + y) = 0
    rw [total_add, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change total x = 0 at hx
    change total (a • x) = 0
    rw [total_smul, hx, mul_zero]

private def originalPlaneMetric : MetricSpace stablePlane := inferInstance

local instance planeNormedAddCommGroup : NormedAddCommGroup stablePlane :=
  inferInstanceAs (NormedAddCommGroup planeSubmodule)

local instance planeNormedSpace : NormedSpace ℝ stablePlane :=
  inferInstanceAs (NormedSpace ℝ planeSubmodule)

private theorem planeMetric_unchanged :
    planeNormedAddCommGroup.toMetricSpace = originalPlaneMetric := rfl

/-- The chart restricts to a homeomorphism from the literal metric ball. -/
def windowHomeomorph (p : BoundarySpace) (n : ℕ) :
    (Metric.ball p.val (εn n) : Set stablePlane) ≃ₜ
      (window p n : Set SphereThree) :=
  (Homeomorph.setCongr (window_preimage p n).symm).trans
    (planeToSphere_isOpenEmbedding.isEmbedding.homeomorphOfSubsetRange
      (window_subset_range p n))

theorem windowHomeomorph_val (p : BoundarySpace) (n : ℕ)
    (x : Metric.ball p.val (εn n)) :
    (windowHomeomorph p n x).val = planeToSphere x.val := rfl

/- The nested cover member is homeomorphic to the ambient window by the
   literal subtype-value map.  This is needed because MV is applied to the
   cover inside `actualW`, while the accepted chart is stated in `SphereThree`.
-/
def windowInWHomeomorph (p : BoundarySpace) (n : ℕ) :
    (windowInW p n) ≃ₜ (window p n : Set SphereThree) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y :=
    ⟨⟨y.val, window_subset_actualW p n y.property⟩, y.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

def windowInWToBallHomeomorph (p : BoundarySpace) (n : ℕ) :
    (windowInW p n) ≃ₜ
      (Metric.ball p.val (εn n) : Set stablePlane) :=
  (windowInWHomeomorph p n).trans (windowHomeomorph p n).symm

/- The first cover member has the same literal subtype-value comparison. -/
def omegaInWHomeomorph (p : BoundarySpace) (n : ℕ) :
    (omegaInW p n) ≃ₜ (omega : Set SphereThree) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y :=
    ⟨⟨y.val, omega_subset_actualW p n y.property⟩, y.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem window_contractible (p : BoundarySpace) (n : ℕ) :
    ContractibleSpace (window p n : Set SphereThree) := by
  letI : ContractibleSpace (Metric.ball p.val (εn n) : Set stablePlane) :=
    (convex_ball (p.val : stablePlane) (εn n)).contractibleSpace
      ⟨p.val, Metric.mem_ball_self (εn_pos n)⟩
  exact (windowHomeomorph p n).symm.contractibleSpace

theorem windowInW_contractible (p : BoundarySpace) (n : ℕ) :
    ContractibleSpace (windowInW p n) := by
  letI : ContractibleSpace (Metric.ball p.val (εn n) : Set stablePlane) :=
    (convex_ball (p.val : stablePlane) (εn n)).contractibleSpace
      ⟨p.val, Metric.mem_ball_self (εn_pos n)⟩
  exact (windowInWToBallHomeomorph p n).contractibleSpace

theorem windowQZH1zero (p : BoundarySpace) (n : ℕ) :
    IsZero (actualPositiveH1 (TopCat.of (window p n : Set SphereThree))) := by
  letI : ContractibleSpace (window p n : Set SphereThree) :=
    window_contractible p n
  exact
    (isZero_reducedSingularHomology_of_contractible qzCoefficients
      (TopCat.of (window p n : Set SphereThree)) 1).of_iso
      (positiveH1VendorIso (TopCat.of (window p n : Set SphereThree))).symm

theorem windowInWQZH1zero (p : BoundarySpace) (n : ℕ) :
    IsZero (actualPositiveH1 (TopCat.of (windowInW p n))) := by
  letI : ContractibleSpace (windowInW p n) :=
    windowInW_contractible p n
  exact
    (isZero_reducedSingularHomology_of_contractible qzCoefficients
      (TopCat.of (windowInW p n)) 1).of_iso
      (positiveH1VendorIso (TopCat.of (windowInW p n))).symm

/- Transport a supplied literal omega H1 vanishing statement to the nested
   cover member used by the Mayer--Vietoris construction. -/
theorem omegaInWQZH1zero_of_ambient (p : BoundarySpace) (n : ℕ)
    (hω : IsZero (actualPositiveH1 (TopCat.of (omega : Set SphereThree)))) :
    IsZero (actualPositiveH1 (TopCat.of (omegaInW p n))) := by
  let e := (omegaInWHomeomorph p n).toHomotopyEquiv
  have hωvendor :
      IsZero (reducedSingularHomology qzCoefficients
        (TopCat.of (omega : Set SphereThree)) 1) :=
    hω.of_iso (positiveH1VendorIso (TopCat.of (omega : Set SphereThree)))
  have hωvendor' :
      IsZero (reducedSingularHomology qzCoefficients
        (TopCat.of (omegaInW p n)) 1) :=
    hωvendor.of_iso
      (reducedSingularHomologyIso qzCoefficients
        (X := TopCat.of (omegaInW p n))
        (Y := TopCat.of (omega : Set SphereThree)) e 1)
  exact hωvendor'.of_iso
    (positiveH1VendorIso (TopCat.of (omegaInW p n))).symm

/-! ## The actual Q/Z MV map and its conditional monomorphy -/

def actualWConnectingMap (p : BoundarySpace) (n : ℕ)
    (hω : IsOpen (omegaInW p n)) (hw : IsOpen (windowInW p n))
    (hcover : ∀ x : actualW p n,
      x ∈ omegaInW p n ∨ x ∈ windowInW p n) :
    actualPositiveH1 (actualWTop p n) ⟶
      R148QZReducedH0.reducedZero
        (TopCat.of ((omegaInW p n ∩ windowInW p n) : Set (actualW p n))) :=
  qzOpenMayerVietorisConnectingMap (actualWTop p n)
    (omegaInW p n) (windowInW p n) hω hw hcover

theorem actualWConnectingMap_naturality
    (p : BoundarySpace) {n m : ℕ} (f : actualWTop p m ⟶ actualWTop p n)
    (hωm : IsOpen (omegaInW p m)) (hwm : IsOpen (windowInW p m))
    (hcm : ∀ x : actualW p m,
      x ∈ omegaInW p m ∨ x ∈ windowInW p m)
    (hωn : IsOpen (omegaInW p n)) (hwn : IsOpen (windowInW p n))
    (hcn : ∀ x : actualW p n,
      x ∈ omegaInW p n ∨ x ∈ windowInW p n)
    (hω : Set.MapsTo f (omegaInW p m) (omegaInW p n))
    (hw : Set.MapsTo f (windowInW p m) (windowInW p n)) :
    actualPositiveH1Map f ≫ actualWConnectingMap p n hωn hwn hcn =
      actualWConnectingMap p m hωm hwm hcm ≫
        R148QZReducedH0.reducedZeroMap
          (relativeSubspaceMap f (hω.inter_inter hw)) := by
  exact qzOpenMayerVietorisConnectingMap_naturality f hω hw hωm hwm hcm
    hωn hwn hcn

theorem actualWConnectingMap_mono_of_omegaH1zero
    (p : BoundarySpace) (n : ℕ)
    (hω : IsZero (actualPositiveH1 (TopCat.of (omega : Set SphereThree)))) :
    Mono (actualWConnectingMap p n (omegaInW_isOpen p n)
      (windowInW_isOpen p n) (actualW_cover p n)) := by
  have hω' := omegaInWQZH1zero_of_ambient p n hω
  exact qzOpenMayerVietorisConnectingMap_mono
    (actualWTop p n) (omegaInW p n) (windowInW p n)
    (omegaInW_isOpen p n) (windowInW_isOpen p n) (actualW_cover p n)
    hω' (windowInWQZH1zero p n)

/-! ## Same-index bonding geometry and the exact remaining bridge -/

theorem actualW_subset {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    actualWSet p m ⊆ actualWSet p n := by
  intro x hx
  change x ∉ sphereClosedStage p n
  intro hxn
  apply hx
  rcases hxn with ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  change εn n ≤ dist a p at ha
  change εn m ≤ dist a p
  exact (εn_antitone hnm).trans ha

def actualWInclusion {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    actualWTop p m ⟶ actualWTop p n :=
  IntegerHomology.setInclusion (actualW_subset hnm)

theorem actualWInclusion_mapsTo_omega {p : BoundarySpace} {n m : ℕ}
    (hnm : n ≤ m) :
    Set.MapsTo (actualWInclusion hnm) (omegaInW p m) (omegaInW p n) := by
  intro x hx
  exact hx

theorem actualWInclusion_mapsTo_window {p : BoundarySpace} {n m : ℕ}
    (hnm : n ≤ m) :
    Set.MapsTo (actualWInclusion hnm) (windowInW p m) (windowInW p n) := by
  intro x hx
  exact window_antitone p hnm hx

theorem actualWInclusion_mapsTo_insideWindow {p : BoundarySpace} {n m : ℕ}
    (hnm : n ≤ m) :
    Set.MapsTo (actualWInclusion hnm) (insideWindowInW p m) (insideWindowInW p n) := by
  intro x hx
  exact ⟨hx.1, window_antitone p hnm hx.2⟩

theorem actualWInclusion_mapsTo_outsideWindow {p : BoundarySpace} {n m : ℕ}
    (hnm : n ≤ m) :
    Set.MapsTo (actualWInclusion hnm) (outsideWindowInW p m) (outsideWindowInW p n) := by
  intro x hx
  exact ⟨hx.1, window_antitone p hnm hx.2⟩

theorem actualWConnectingMap_bonding_eq_zero_of_intersectionBridge
    (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m)
    (hω : IsZero (actualPositiveH1 (TopCat.of (omega : Set SphereThree))))
    (hbridge :
      R148QZReducedH0.reducedZeroMap
        (relativeSubspaceMap (actualWInclusion (p := p) hnm)
        ((actualWInclusion_mapsTo_omega (p := p) hnm).inter_inter
          (actualWInclusion_mapsTo_window (p := p) hnm))) = 0) :
    actualPositiveH1Map (actualWInclusion (p := p) hnm) = 0 := by
  letI : Mono (actualWConnectingMap p n (omegaInW_isOpen p n)
      (windowInW_isOpen p n) (actualW_cover p n)) :=
    actualWConnectingMap_mono_of_omegaH1zero p n hω
  apply (cancel_mono (actualWConnectingMap p n
    (omegaInW_isOpen p n) (windowInW_isOpen p n) (actualW_cover p n))).1
  have hnat := actualWConnectingMap_naturality p
    (actualWInclusion (p := p) hnm)
    (omegaInW_isOpen p m) (windowInW_isOpen p m) (actualW_cover p m)
    (omegaInW_isOpen p n) (windowInW_isOpen p n) (actualW_cover p n)
    (actualWInclusion_mapsTo_omega (p := p) hnm)
    (actualWInclusion_mapsTo_window (p := p) hnm)
  rw [hnat, hbridge, comp_zero, zero_comp]

/-! The accepted side pro-zero pair is exposed at the exact ambient sets. -/

theorem actual_side_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      R148QZReducedH0.reducedZeroMap
          (setInclusion (insideWindow_mono p hnm)) = 0 ∧
      R148QZReducedH0.reducedZeroMap
          (setInclusion (outsideWindow_mono p hnm)) = 0 :=
  boundary_two_sided_reducedZero_proZero p

end RauzyN4.R148ActualComplementMayerVietoris
