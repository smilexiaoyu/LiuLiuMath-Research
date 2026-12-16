import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.ContinuousMap.Basic

/-! Exact indices for the ambient-neighborhood form of Alexander duality.
In a compact Hausdorff ambient space, every open neighborhood of K is the
complement of one actual compact support in Kᶜ, and conversely.  Restricting
neighborhoods corresponds to increasing supports.  No regularity of K is
assumed, and no duality or homology is asserted in this file. -/

noncomputable section
open Set TopologicalSpace
namespace RauzyN4.R148CompactComplementIndex
set_option autoImplicit false

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- All open neighborhoods, ordered in the direction of restriction. -/
abbrev Neighborhood (K : Set X) := OrderDual {U : Opens X // K ⊆ (U : Set X)}

def ambientSupport {K : Set X} (L : Compacts (Kᶜ : Set X)) : Set X :=
  Subtype.val '' (L : Set (Kᶜ : Set X))

theorem ambientSupport_isCompact {K : Set X} (L : Compacts (Kᶜ : Set X)) :
    IsCompact (ambientSupport L) := L.isCompact.image continuous_subtype_val

theorem ambientSupport_subset_compl {K : Set X} (L : Compacts (Kᶜ : Set X)) :
    ambientSupport L ⊆ Kᶜ := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

/-- The compact support is literally the complement of the open neighborhood,
regarded as a subset of the complement of K. -/
def compactAway (K : Set X) (U : Neighborhood K) : Compacts (Kᶜ : Set X) where
  carrier := Subtype.val ⁻¹' (U.val : Set X)ᶜ
  isCompact' := by
    apply _root_.Topology.IsInducing.subtypeVal.isCompact_preimage'
      U.val.isOpen.isClosed_compl.isCompact
    intro x hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    exact fun hxK => hx (U.property hxK)

@[simp] theorem mem_compactAway (K : Set X) (U : Neighborhood K)
    (x : (Kᶜ : Set X)) : x ∈ compactAway K U ↔ x.val ∉ (U.val : Set X) := Iff.rfl

theorem ambientSupport_compactAway (K : Set X) (U : Neighborhood K) :
    ambientSupport (compactAway K U) = (U.val : Set X)ᶜ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, fun hxK => hx (U.property hxK)⟩, hx, rfl⟩

/-- An actual compact support in Kᶜ determines an ambient open neighborhood. -/
def outsideSupport (K : Set X) (L : Compacts (Kᶜ : Set X)) : Neighborhood K :=
  ⟨⟨(ambientSupport L)ᶜ, (ambientSupport_isCompact L).isClosed.isOpen_compl⟩,
    fun x hxK hxL => ambientSupport_subset_compl L hxL hxK⟩

@[simp] theorem outsideSupport_carrier (K : Set X) (L : Compacts (Kᶜ : Set X)) :
    ((outsideSupport K L).val : Set X) = (ambientSupport L)ᶜ := rfl

theorem compactAway_outsideSupport (K : Set X) (L : Compacts (Kᶜ : Set X)) :
    compactAway K (outsideSupport K L) = L := by
  apply Compacts.ext
  ext x
  change (¬ ¬ x.val ∈ ambientSupport L) ↔ x ∈ L
  rw [not_not]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := Subtype.ext hxy
    subst y
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem outsideSupport_compactAway (K : Set X) (U : Neighborhood K) :
    outsideSupport K (compactAway K U) = U := by
  apply Subtype.ext
  apply SetLike.coe_injective
  change (ambientSupport (compactAway K U))ᶜ = (U.val : Set X)
  rw [ambientSupport_compactAway, compl_compl]

theorem compactAway_le_iff (K : Set X) (U V : Neighborhood K) :
    compactAway K U ≤ compactAway K V ↔ U ≤ V := by
  constructor
  · intro h x hxV
    by_contra hxU
    have hxK : x ∈ Kᶜ := fun hK => hxU (U.property hK)
    exact (h (show (⟨x, hxK⟩ : (Kᶜ : Set X)) ∈ compactAway K U from hxU)) hxV
  · intro h x hxU hxV
    exact hxU (h hxV)

/-- Exact index equivalence, stronger than a cofinality assertion. -/
def neighborhoodCompactOrderIso (K : Set X) :
    Neighborhood K ≃o Compacts (Kᶜ : Set X) where
  toFun := compactAway K
  invFun := outsideSupport K
  left_inv := outsideSupport_compactAway K
  right_inv := compactAway_outsideSupport K
  map_rel_iff' := fun {U V} => compactAway_le_iff K U V

/-- Enlarging K sends a compact subset of its complement into the smaller
complement by the literal subtype inclusion. -/
def supportInclusion {K L : Set X} (hKL : K ⊆ L) : (Lᶜ : Set X) → (Kᶜ : Set X) :=
  fun x => ⟨x.val, fun hxK => x.property (hKL hxK)⟩

theorem supportInclusion_continuous {K L : Set X} (hKL : K ⊆ L) :
    Continuous (supportInclusion hKL) := continuous_subtype_val.subtype_mk _

def mapSupport {K L : Set X} (hKL : K ⊆ L)
    (A : Compacts (Lᶜ : Set X)) : Compacts (Kᶜ : Set X) :=
  A.map (supportInclusion hKL) (supportInclusion_continuous hKL)

def forgetNeighborhood {K L : Set X} (hKL : K ⊆ L)
    (U : Neighborhood L) : Neighborhood K := ⟨U.val, hKL.trans U.property⟩

/-- The compact-index correspondence commutes with actual inclusions of K. -/
theorem compactAway_natural {K L : Set X} (hKL : K ⊆ L) (U : Neighborhood L) :
    compactAway K (forgetNeighborhood hKL U) = mapSupport hKL (compactAway L U) := by
  apply Compacts.ext
  ext x
  constructor
  · intro hx
    have hxL : x.val ∈ Lᶜ := fun hL => hx (U.property hL)
    exact ⟨⟨x.val, hxL⟩, hx, Subtype.ext rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have hv : y.val = x.val := congrArg Subtype.val hxy
    change x.val ∉ (U.val : Set X)
    change y.val ∉ (U.val : Set X) at hy
    rw [← hv]
    exact hy

theorem ambientSupport_mapSupport {K L : Set X} (hKL : K ⊆ L)
    (A : Compacts (Lᶜ : Set X)) : ambientSupport (mapSupport hKL A) = ambientSupport A := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨supportInclusion hKL z, ⟨z, hz, rfl⟩, rfl⟩

theorem outsideSupport_natural {K L : Set X} (hKL : K ⊆ L)
    (A : Compacts (Lᶜ : Set X)) :
    outsideSupport K (mapSupport hKL A) = forgetNeighborhood hKL (outsideSupport L A) := by
  apply Subtype.ext
  apply SetLike.coe_injective
  change (ambientSupport (mapSupport hKL A))ᶜ = (ambientSupport A)ᶜ
  rw [ambientSupport_mapSupport]

end RauzyN4.R148CompactComplementIndex
