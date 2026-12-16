import RauzyN4.R148RelativeLocalSupport
import RauzyN4.R148ActualBoundaryLocalH2Closed
import Mathlib.Topology.LocallyConstant.Basic

/-! Integer local degree of an actual relative two-class on the original
boundary. Its local constancy follows from finite-chain support, not planar
charts. The same accepted global fundamental class fixes all coordinates. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148BoundaryRelativeDegree
open R148RelativeLocalSupport R148ActualBoundaryLocalH2
open R148ActualBoundaryLocalH2Closed R148BoundaryAbsoluteHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

abbrev SupportedH2 (K : Set BoundarySpace) : ModuleCat ℤ :=
  IntegerHomology.relativeHomology (TopCat.of BoundarySpace) Kᶜ 2

def atPoint (K : Set BoundarySpace) (p : K) :
    SupportedH2 K ⟶ BoundaryLocalHomology p.val 2 :=
  restrict 2 (singleton_subset_iff.mpr p.property)

def degree (K : Set BoundarySpace) (a : SupportedH2 K) (p : K) : ℤ :=
  actualBoundaryLocalH2Equiv p.val (atPoint K p a)

/-- The relative image of the specified whole-boundary integer coordinate. -/
def globalClass (K : Set BoundarySpace) (k : ℤ) : SupportedH2 K :=
  localizationMap (TopCat.of BoundarySpace) Kᶜ 2 (boundaryIntegerH2Equiv.symm k)

@[simp] theorem atPoint_globalClass (K : Set BoundarySpace) (k : ℤ) (p : K) :
    atPoint K p (globalClass K k) =
      boundaryLocalizationMap p.val 2 (boundaryIntegerH2Equiv.symm k) := by
  exact ConcreteCategory.congr_hom
    (localizationMap_subset (TopCat.of BoundarySpace)
      (compl_subset_compl.mpr (singleton_subset_iff.mpr p.property)) 2)
    (boundaryIntegerH2Equiv.symm k)

@[simp] theorem degree_globalClass (K : Set BoundarySpace) (k : ℤ) (p : K) :
    degree K (globalClass K k) p = k := by
  rw [degree, atPoint_globalClass, actualBoundaryLocalH2Equiv_localization]
  exact boundaryIntegerH2Equiv.apply_symm_apply k

theorem degree_eq_iff (K : Set BoundarySpace) (a : SupportedH2 K)
    (p : K) (k : ℤ) :
    degree K a p = k ↔ atPoint K p (a - globalClass K k) = 0 := by
  have hh : actualBoundaryLocalH2Equiv p.val
      (atPoint K p (a - globalClass K k)) = degree K a p - k := by
    change actualBoundaryLocalH2Equiv p.val
      ((atPoint K p).hom (a - globalClass K k)) = _
    rw [map_sub, map_sub]
    exact congrArg (fun z : ℤ => degree K a p - z) (degree_globalClass K k p)
  constructor
  · intro he
    apply (actualBoundaryLocalH2Equiv p.val).injective
    rw [hh, he, sub_self, map_zero]
  · intro he
    rw [he, map_zero] at hh
    exact sub_eq_zero.mp hh.symm

/-- This also applies when K is not closed, compact, or a manifold. -/
theorem degree_isLocallyConstant (K : Set BoundarySpace) (a : SupportedH2 K) :
    IsLocallyConstant (degree K a) := by
  letI := boundarySpace_compactSpace
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  let k := degree K a p
  have hz : atPoint K p (a - globalClass K k) = 0 :=
    (degree_eq_iff K a p k).mp rfl
  obtain ⟨L, hL, hpL, _, hr⟩ := exists_compact_restriction_zero
    2 K univ p.val p.property isOpen_univ (mem_univ _)
    (a - globalClass K k) hz
  refine ⟨Subtype.val ⁻¹' interior L,
    isOpen_interior.preimage continuous_subtype_val, hpL, ?_⟩
  intro q hq
  apply (degree_eq_iff K a q k).mpr
  exact point_restriction_zero_of_restriction_zero 2
    (show K ∩ L ⊆ K from inter_subset_left)
    (a - globalClass K k) hr q.val ⟨q.property, interior_subset hq⟩

/-- Distinct local degree values forbid even a connected carrier in the
complement of the relative boundary. This is a geometric obstruction. -/
theorem degree_eq_on_preconnected (K : Set BoundarySpace) (a : SupportedH2 K)
    {S : Set K} (hS : _root_.IsPreconnected S) {p q : K} (hp : p ∈ S) (hq : q ∈ S) :
    degree K a p = degree K a q :=
  (degree_isLocallyConstant K a).apply_eq_of_isPreconnected hS hp hq

def nonzeroRegion (K : Set BoundarySpace) (a : SupportedH2 K) : Set BoundarySpace :=
  Subtype.val '' {p : K | degree K a p ≠ 0}

theorem nonzeroRegion_isOpen (K : Set BoundarySpace) (hK : IsOpen K)
    (a : SupportedH2 K) : IsOpen (nonzeroRegion K a) :=
  hK.isOpenEmbedding_subtypeVal.isOpenMap _
    (degree_isLocallyConstant K a {0}ᶜ)

theorem nonzeroRegion_subset (K : Set BoundarySpace) (a : SupportedH2 K) :
    nonzeroRegion K a ⊆ K := by
  rintro _ ⟨p, _, rfl⟩
  exact p.property

end RauzyN4.R148BoundaryRelativeDegree
