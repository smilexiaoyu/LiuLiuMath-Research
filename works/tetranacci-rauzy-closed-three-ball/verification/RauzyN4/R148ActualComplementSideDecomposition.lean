import RauzyN4.R148ActualComplementMayerVietoris
import RauzyN4.R148QZDisjointH0Kernel
import DifferentialGeometry.Topology.OpenCover.Disjoint

/-!
The literal two-side decompositions needed by the actual complement
Mayer--Vietoris argument.

The two sides are indexed by `Bool`, and are kept as actual subspaces of the
literal complement `W p n`.  The sigma homeomorphisms below are obtained from
the vendor disjoint-open-union construction; no cardinality or connectedness
replacement is made.  The target omega decomposition uses the corresponding
two open pieces of `omegaInW`.  The maps between the two decompositions are
the literal subtype inclusions, and all displayed squares are equalities of
actual `TopCat` morphisms.

This file does not prove that the full reduced H0 of the intersection is
pro-zero.  Its purpose is to expose the labeled kernel input for the later
MV-side-kernel argument.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Topology
open DifferentialGeometry.Homology DifferentialGeometry.Topology

namespace RauzyN4.R148ActualComplementSideDecomposition

open R148ActualComplementMayerVietoris
open R148ActualSphereSides R148ActualSphereQZH0
open R148QZDisjointH0Kernel
open IntegerHomology (setInclusion)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-! ## The two Bool-indexed decompositions -/

/-- The two labeled pieces of the actual cover intersection in `W p n`. -/
def intersectionSide (p : BoundarySpace) (n : ℕ) : Bool → Set (actualW p n)
  | true => insideWindowInW p n
  | false => outsideWindowInW p n

/-- The two labeled pieces of `omegaInW p n`. -/
def omegaSide (p : BoundarySpace) (n : ℕ) : Bool → Set (actualW p n)
  | true => Subtype.val ⁻¹' inside
  | false => Subtype.val ⁻¹' outside

theorem intersectionSide_isOpen (p : BoundarySpace) (n : ℕ) (i : Bool) :
    IsOpen (intersectionSide p n i) := by
  cases i
  · change IsOpen (Subtype.val ⁻¹' (outside ∩ window p n))
    exact (outside_isOpen.inter (window_isOpen p n)).preimage continuous_subtype_val
  · change IsOpen (Subtype.val ⁻¹' (inside ∩ window p n))
    exact (inside_isOpen.inter (window_isOpen p n)).preimage continuous_subtype_val

theorem omegaSide_isOpen (p : BoundarySpace) (n : ℕ) (i : Bool) :
    IsOpen (omegaSide p n i) := by
  cases i
  · change IsOpen (Subtype.val ⁻¹' outside)
    exact outside_isOpen.preimage continuous_subtype_val
  · change IsOpen (Subtype.val ⁻¹' inside)
    exact inside_isOpen.preimage continuous_subtype_val

theorem intersectionSide_pairwise_disjoint (p : BoundarySpace) (n : ℕ) :
    Pairwise (fun i j : Bool =>
      Disjoint (intersectionSide p n i) (intersectionSide p n j)) := by
  intro i j hij
  cases i with
  | false =>
      cases j with
      | false => exact (hij rfl).elim
      | true => exact (insideWindowInW_disjoint_outsideWindowInW p n).symm
  | true =>
      cases j with
      | false => exact insideWindowInW_disjoint_outsideWindowInW p n
      | true => exact (hij rfl).elim

theorem omegaSide_pairwise_disjoint (p : BoundarySpace) (n : ℕ) :
    Pairwise (fun i j : Bool =>
      Disjoint (omegaSide p n i) (omegaSide p n j)) := by
  intro i j hij
  cases i with
  | false =>
      cases j with
      | false => exact (hij rfl).elim
      | true =>
          rw [disjoint_left]
          intro x hx hy
          change (x : SphereThree) ∈ outside at hx
          change (x : SphereThree) ∈ inside at hy
          exact inside_disjoint_outside.le_bot ⟨hy, hx⟩
  | true =>
      cases j with
      | false =>
          rw [disjoint_left]
          intro x hx hy
          change (x : SphereThree) ∈ inside at hx
          change (x : SphereThree) ∈ outside at hy
          exact inside_disjoint_outside.le_bot ⟨hx, hy⟩
      | true => exact (hij rfl).elim

theorem intersectionSide_iUnion (p : BoundarySpace) (n : ℕ) :
    (⋃ i, intersectionSide p n i) =
      omegaInW p n ∩ windowInW p n := by
  calc
    (⋃ i, intersectionSide p n i) =
        insideWindowInW p n ∪ outsideWindowInW p n := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        cases i with
        | false => exact Or.inr hi
        | true => exact Or.inl hi
      · intro hx
        rcases hx with hi | ho
        · exact Set.mem_iUnion.mpr ⟨true, hi⟩
        · exact Set.mem_iUnion.mpr ⟨false, ho⟩
    _ = omegaInW p n ∩ windowInW p n :=
      (omegaInW_inter_windowInW_eq_side_union p n).symm

theorem omegaSide_iUnion (p : BoundarySpace) (n : ℕ) :
    (⋃ i, omegaSide p n i) = omegaInW p n := by
  calc
    (⋃ i, omegaSide p n i) =
        (Subtype.val ⁻¹' inside : Set (actualW p n)) ∪
          (Subtype.val ⁻¹' outside : Set (actualW p n)) := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        cases i with
        | false => exact Or.inr hi
        | true => exact Or.inl hi
      · intro hx
        rcases hx with hi | ho
        · exact Set.mem_iUnion.mpr ⟨true, hi⟩
        · exact Set.mem_iUnion.mpr ⟨false, ho⟩
    _ = omegaInW p n := by
      ext x
      change ((x : SphereThree) ∈ inside ∨
        (x : SphereThree) ∈ outside) ↔ (x : SphereThree) ∈ omega
      simpa only [omega_eq_inside_union_outside, mem_union]

/-- The labeled intersection is homeomorphic to the literal intersection. -/
def intersectionSigmaHomeomorph (p : BoundarySpace) (n : ℕ) :
    (Σ i, intersectionSide p n i) ≃ₜ
      ((omegaInW p n ∩ windowInW p n) : Set (actualW p n)) :=
  (disjointOpenUnionHomeomorph (intersectionSide p n)
      (intersectionSide_isOpen p n) (intersectionSide_pairwise_disjoint p n)).trans
    (Homeomorph.setCongr (intersectionSide_iUnion p n))

/-- The labeled omega target is homeomorphic to the literal `omegaInW`. -/
def omegaSigmaHomeomorph (p : BoundarySpace) (n : ℕ) :
    (Σ i, omegaSide p n i) ≃ₜ omegaInW p n :=
  (disjointOpenUnionHomeomorph (omegaSide p n)
      (omegaSide_isOpen p n) (omegaSide_pairwise_disjoint p n)).trans
    (Homeomorph.setCongr (omegaSide_iUnion p n))

/-! ## The side inclusions and the sigma square -/

theorem intersectionSide_subset_omegaSide (p : BoundarySpace) (n : ℕ) (i : Bool) :
    intersectionSide p n i ⊆ omegaSide p n i := by
  cases i
  · intro x hx
    change (x : SphereThree) ∈ outside ∩ window p n at hx
    change (x : SphereThree) ∈ outside
    exact hx.1
  · intro x hx
    change (x : SphereThree) ∈ inside ∩ window p n at hx
    change (x : SphereThree) ∈ inside
    exact hx.1

def qSide (p : BoundarySpace) (n : ℕ) (i : Bool) :
    TopCat.of (intersectionSide p n i) ⟶ TopCat.of (omegaSide p n i) :=
  setInclusion (intersectionSide_subset_omegaSide p n i)

def qSigmaMap (p : BoundarySpace) (n : ℕ) :
    TopCat.of (Σ i, intersectionSide p n i) ⟶
      TopCat.of (Σ i, omegaSide p n i) :=
  R148QZDisjointH0Kernel.sigmaMap (qSide p n)

def intersectionToOmega (p : BoundarySpace) (n : ℕ) :
    TopCat.of ((omegaInW p n ∩ windowInW p n) : Set (actualW p n)) ⟶
      TopCat.of (omegaInW p n) :=
  setInclusion (show omegaInW p n ∩ windowInW p n ⊆ omegaInW p n from inter_subset_left)

theorem qSigma_intersection_square (p : BoundarySpace) (n : ℕ) :
    qSigmaMap p n ≫ (TopCat.isoOfHomeo (omegaSigmaHomeomorph p n)).hom =
      (TopCat.isoOfHomeo (intersectionSigmaHomeomorph p n)).hom ≫
        intersectionToOmega p n := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

/-! ## Actual bonding maps and commuting squares -/

theorem intersectionSide_mapsTo {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m)
    (i : Bool) :
    Set.MapsTo (actualWInclusion (p := p) hnm)
      (intersectionSide p m i) (intersectionSide p n i) := by
  cases i
  · exact actualWInclusion_mapsTo_outsideWindow (p := p) hnm
  · exact actualWInclusion_mapsTo_insideWindow (p := p) hnm

theorem omegaSide_mapsTo {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m)
    (i : Bool) :
    Set.MapsTo (actualWInclusion (p := p) hnm)
      (omegaSide p m i) (omegaSide p n i) := by
  cases i
  · intro x hx
    change (x : SphereThree) ∈ outside at hx ⊢
    exact hx
  · intro x hx
    change (x : SphereThree) ∈ inside at hx ⊢
    exact hx

def intersectionSideMap {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) (i : Bool) :
    TopCat.of (intersectionSide p m i) ⟶ TopCat.of (intersectionSide p n i) :=
  relativeSubspaceMap (actualWInclusion (p := p) hnm)
    (intersectionSide_mapsTo (p := p) hnm i)

def omegaSideMap {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) (i : Bool) :
    TopCat.of (omegaSide p m i) ⟶ TopCat.of (omegaSide p n i) :=
  relativeSubspaceMap (actualWInclusion (p := p) hnm)
    (omegaSide_mapsTo (p := p) hnm i)

theorem qSide_bonding_square {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m)
    (i : Bool) :
    intersectionSideMap hnm i ≫ qSide p n i =
      qSide p m i ≫ omegaSideMap hnm i := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

def intersectionBondingMap {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    TopCat.of ((omegaInW p m ∩ windowInW p m) : Set (actualW p m)) ⟶
      TopCat.of ((omegaInW p n ∩ windowInW p n) : Set (actualW p n)) :=
  relativeSubspaceMap (actualWInclusion (p := p) hnm)
    ((actualWInclusion_mapsTo_omega (p := p) hnm).inter_inter
      (actualWInclusion_mapsTo_window (p := p) hnm))

def omegaBondingMap {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    TopCat.of (omegaInW p m) ⟶ TopCat.of (omegaInW p n) :=
  relativeSubspaceMap (actualWInclusion (p := p) hnm)
    (actualWInclusion_mapsTo_omega (p := p) hnm)

theorem intersection_inclusion_bonding_square
    {p : BoundarySpace} {n m : ℕ} (hnm : n ≤ m) :
    intersectionBondingMap (p := p) (n := n) (m := m) hnm ≫
        intersectionToOmega p n =
      intersectionToOmega p m ≫ omegaBondingMap (p := p) (n := n) (m := m) hnm := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

end RauzyN4.R148ActualComplementSideDecomposition
