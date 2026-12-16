import RauzyN4.R148ActualComplementSideDecomposition
import RauzyN4.R148ActualSphereQZH0

/-!
Transport of the accepted same-side Q/Z reduced-H0 pro-zero maps to the
literal `Bool`-labeled side family inside the actual complement.

The source-side maps in `R148ActualSphereQZH0` use the ambient sphere
subspaces `inside ∩ window` and `outside ∩ window`.  The actual MV
intersection uses their corresponding subspaces inside the literal subtype
`actualW p n`.  The homeomorphisms and inclusion squares below identify these
two presentations, and the final theorem supplies one later index killing
both labeled actual-side maps.

No full-intersection reduced-H0 vanishing, puncture H1, or local H2 statement
is made here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Topology
open DifferentialGeometry.Homology DifferentialGeometry.Topology

namespace RauzyN4.R148ActualComplementSideHomology

open R148ActualComplementMayerVietoris
open R148ActualComplementSideDecomposition
open R148ActualSphereCompactification R148ActualSphereSides R148ActualSphereQZH0
open R148QZReducedH0
open IntegerHomology (setInclusion)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-! ## Ambient side family and actual subtype homeomorphisms -/

/-- The ambient sphere presentation of the two intersection sides. -/
def ambientIntersectionSide (p : BoundarySpace) (n : ℕ) : Bool → Set SphereThree
  | true => inside ∩ window p n
  | false => outside ∩ window p n

theorem ambientIntersectionSide_subset_actualW (p : BoundarySpace) (n : ℕ)
    (i : Bool) : ambientIntersectionSide p n i ⊆ actualWSet p n := by
  cases i
  · intro x hx
    exact window_subset_actualW p n hx.2
  · intro x hx
    exact window_subset_actualW p n hx.2

/-- A general value homeomorphism from a preimage subspace in `W` to its
ambient sphere subspace. -/
def preimageSetHomeomorph (p : BoundarySpace) (n : ℕ)
    {s : Set SphereThree} (hs : s ⊆ actualWSet p n) :
    (Subtype.val ⁻¹' s : Set (actualW p n)) ≃ₜ (s : Set SphereThree) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y :=
    ⟨⟨y.val, hs y.property⟩, y.property⟩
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

def intersectionSideHomeomorph (p : BoundarySpace) (n : ℕ) (i : Bool) :
    intersectionSide p n i ≃ₜ ambientIntersectionSide p n i := by
  cases i
  · exact preimageSetHomeomorph p n (ambientIntersectionSide_subset_actualW p n false)
  · exact preimageSetHomeomorph p n (ambientIntersectionSide_subset_actualW p n true)

theorem ambientIntersectionSide_mono {p : BoundarySpace} {n m : ℕ}
    (hnm : n ≤ m) (i : Bool) :
    ambientIntersectionSide p m i ⊆ ambientIntersectionSide p n i := by
  cases i
  · exact outsideWindow_mono p hnm
  · exact insideWindow_mono p hnm

def intersectionSideAmbientMap {p : BoundarySpace} {n m : ℕ}
    (hnm : n ≤ m) (i : Bool) :
    TopCat.of (ambientIntersectionSide p m i) ⟶
      TopCat.of (ambientIntersectionSide p n i) :=
  setInclusion (ambientIntersectionSide_mono hnm i)

/-! ## Sigma-level bonding naturality -/

/-- The actual intersection sigma homeomorphisms commute with the bonding
map, component by component through the literal subtype inclusion. -/
theorem intersectionSigmaHomeomorph_bonding_square
    {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    (TopCat.isoOfHomeo (intersectionSigmaHomeomorph p m)).hom ≫
        intersectionBondingMap (p := p) (n := n) (m := m) hnm =
      R148QZDisjointH0Kernel.sigmaMap
          (intersectionSideMap (p := p) hnm) ≫
        (TopCat.isoOfHomeo (intersectionSigmaHomeomorph p n)).hom := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

/-! ## Actual/ambient inclusion squares -/

theorem intersectionSideHomeomorph_inclusion_square
    {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) (i : Bool) :
    intersectionSideMap (p := p) hnm i ≫
        (TopCat.isoOfHomeo (intersectionSideHomeomorph p n i)).hom =
      (TopCat.isoOfHomeo (intersectionSideHomeomorph p m i)).hom ≫
        intersectionSideAmbientMap (p := p) (n := n) (m := m) hnm i := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  cases i <;> rfl

def intersectionSideReducedZeroIso (p : BoundarySpace) (n : ℕ) (i : Bool) :
    reducedZero (TopCat.of (intersectionSide p n i)) ≅
      reducedZero (TopCat.of (ambientIntersectionSide p n i)) :=
  reducedZeroFunctor.mapIso
    (TopCat.isoOfHomeo (intersectionSideHomeomorph p n i))

theorem intersectionSideReducedZero_inclusion_square
    {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) (i : Bool) :
    reducedZeroMap (intersectionSideMap (p := p) hnm i) ≫
        (intersectionSideReducedZeroIso p n i).hom =
      (intersectionSideReducedZeroIso p m i).hom ≫
        reducedZeroMap (intersectionSideAmbientMap (p := p) (n := n) (m := m) hnm i) := by
  change reducedZeroMap _ ≫ reducedZeroMap _ =
    reducedZeroMap _ ≫ reducedZeroMap _
  rw [← reducedZeroMap_comp, ← reducedZeroMap_comp,
    intersectionSideHomeomorph_inclusion_square
      (p := p) (n := n) (m := m) hnm i]

theorem intersectionSide_reducedZeroMap_eq_zero_of_ambient
    {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) (i : Bool)
    (hzero : reducedZeroMap
      (intersectionSideAmbientMap (p := p) (n := n) (m := m) hnm i) = 0) :
    reducedZeroMap (intersectionSideMap (p := p) hnm i) = 0 := by
  have h := intersectionSideReducedZero_inclusion_square
    (p := p) (n := n) (m := m) hnm i
  rw [hzero, comp_zero] at h
  apply (cancel_mono (intersectionSideReducedZeroIso p n i).hom).1
  simpa only [zero_comp] using h

/-! ## One actual later index kills both labeled side maps -/

theorem intersectionSide_reducedZero_proZero (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      ∀ i : Bool,
        reducedZeroMap (intersectionSideMap (p := p) hnm i) = 0 := by
  intro n
  obtain ⟨m, hnm, hi, ho⟩ :=
    R148ActualSphereQZH0.boundary_two_sided_reducedZero_proZero p n
  refine ⟨m, hnm, ?_⟩
  intro i
  cases i
  · exact intersectionSide_reducedZeroMap_eq_zero_of_ambient
      (p := p) (n := n) (m := m) hnm false ho
  · exact intersectionSide_reducedZeroMap_eq_zero_of_ambient
      (p := p) (n := n) (m := m) hnm true hi

theorem intersectionSide_reducedZero_proZero_pair (p : BoundarySpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      reducedZeroMap (intersectionSideMap (p := p) hnm true) = 0 ∧
      reducedZeroMap (intersectionSideMap (p := p) hnm false) = 0 := by
  intro n
  obtain ⟨m, hnm, hside⟩ := intersectionSide_reducedZero_proZero p n
  exact ⟨m, hnm, hside true, hside false⟩

end RauzyN4.R148ActualComplementSideHomology
