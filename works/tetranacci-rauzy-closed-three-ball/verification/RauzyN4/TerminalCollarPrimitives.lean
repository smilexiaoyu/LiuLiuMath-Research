import DifferentialGeometry.Topology.VanKampen.BoundaryCollarOrientation
import DifferentialGeometry.Topology.FundamentalGroup.Retraction
import Mathlib.Analysis.Convex.Contractible

/-! Local collar primitives, proved from the allowed two-sided embedding and
homotopy-retraction APIs.  This file does not import the excluded closed-cover
or collar-injection modules and does not assume any injection conclusion.
-/

noncomputable section
open Set
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.TerminalCollarPrimitives

set_option autoImplicit false
set_option Elab.async false

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : ThreeManifold.TwoSidedCollar e)

def domainNeighborhood (K : Set X) : Set X := interior K ∪ c.range

theorem isOpen_domainNeighborhood (K : Set X) : IsOpen ((domainNeighborhood c) K) :=
  isOpen_interior.union c.isOpen_range

theorem subset_domainNeighborhood {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e) : K ⊆ (domainNeighborhood c) K := by
  intro x hx
  by_cases hi : x ∈ interior K
  · exact Or.inl hi
  · obtain ⟨b, hb⟩ := hfront ⟨hK.closure_eq.symm ▸ hx, hi⟩
    exact Or.inr ⟨(b, 0), (c.zero_eq b).trans hb⟩

def domainInclusion {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e) : C(K, (domainNeighborhood c) K) :=
  ⟨fun x ↦ ⟨x.val, (subset_domainNeighborhood c) hK hfront x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private def domainRetractionValue (K : Set X) (x : (domainNeighborhood c) K) : X := by
  classical
  exact if hx : x.val ∈ c.range then
    let p := c.homeomorphRange.symm ⟨x.val, hx⟩
    c.toFun (p.1, min p.2 0)
  else x.val

private theorem domainRetractionValue_eq_of_mem {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (x : (domainNeighborhood c) K) (hx : x.val ∈ K) :
    (domainRetractionValue c) K x = x.val := by
  classical
  unfold domainRetractionValue
  split_ifs with hxc
  · let p := c.homeomorphRange.symm ⟨x.val, hxc⟩
    have hp : c.toFun p = x.val :=
      congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨x.val, hxc⟩)
    have ht : p.2 ≤ 0 := (hside p).mp (hp.symm ▸ hx)
    change c.toFun (p.1, min p.2 0) = x.val
    rw [min_eq_left ht]
    exact hp
  · rfl

private theorem domainRetractionValue_mem {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (x : (domainNeighborhood c) K) : (domainRetractionValue c) K x ∈ K := by
  classical
  unfold domainRetractionValue
  split_ifs with hx
  · exact (hside _).mpr (min_le_right _ _)
  · exact interior_subset (x.property.resolve_right hx)

private theorem continuous_domainRetractionValue {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    Continuous ((domainRetractionValue c) K) := by
  let A : Set ((domainNeighborhood c) K) := Subtype.val ⁻¹' interior K
  let C : Set ((domainNeighborhood c) K) := Subtype.val ⁻¹' c.range
  have hA : IsOpen A := isOpen_interior.preimage continuous_subtype_val
  have hC : IsOpen C := c.isOpen_range.preimage continuous_subtype_val
  have hcover : A ∪ C = univ := eq_univ_of_forall fun x ↦ x.property
  rw [← continuousOn_univ, ← hcover, continuousOn_union_iff_of_isOpen hA hC]
  constructor
  · exact continuous_subtype_val.continuousOn.congr
      (fun x hx ↦ (domainRetractionValue_eq_of_mem c) hside x (interior_subset hx))
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : C → c.range := fun x ↦ ⟨x.val.val, x.property⟩
    have hj : Continuous j :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hp := c.homeomorphRange.symm.continuous.comp hj
    have hg : Continuous (fun x : C ↦ c.toFun
        ((c.homeomorphRange.symm (j x)).1, min (c.homeomorphRange.symm (j x)).2 0)) :=
      c.isOpenEmbedding_toFun.continuous.comp
        ((continuous_fst.comp hp).prodMk ((continuous_snd.comp hp).min continuous_const))
    exact hg.congr (fun x ↦ by
      classical
      change c.toFun ((c.homeomorphRange.symm (j x)).1,
        min (c.homeomorphRange.symm (j x)).2 0) = (domainRetractionValue c) K x.val
      unfold domainRetractionValue
      rw [dif_pos (show x.val.val ∈ c.range from x.property)])

def domainRetraction {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    C((domainNeighborhood c) K, K) :=
  ⟨fun x ↦ ⟨(domainRetractionValue c) K x, (domainRetractionValue_mem c) hside x⟩,
    ((continuous_domainRetractionValue c) hside).subtype_mk _⟩

theorem domainRetraction_leftInverse {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    Function.LeftInverse ((domainRetraction c) hside) ((domainInclusion c) hK hfront) := by
  intro x
  exact Subtype.ext ((domainRetractionValue_eq_of_mem c) hside _ x.property)

noncomputable def zeroSection : C(B, c.range) :=
  ⟨fun s => c.homeomorphRange (s, 0),
    c.homeomorphRange.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem zeroSection_coe (s : B) : ((zeroSection c) s).val = e s := c.zero_eq s

noncomputable def rangeHomotopyEquiv : c.range ≃ₕ B :=
  c.homeomorphRange.symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl B).prodCongr
      (ContractibleSpace.hequiv_unit ℝ).some).trans
        (Homeomorph.prodUnique B Unit).toHomotopyEquiv)

theorem rangeHomotopyEquiv_zeroSection (s : B) : (rangeHomotopyEquiv c) ((zeroSection c) s) = s :=
  congrArg Prod.fst (c.homeomorphRange.symm_apply_apply (s, 0))

theorem bijective_fundamentalGroup_map_zeroSection (s : B) :
    Function.Bijective (FundamentalGroup.map (zeroSection c) s) :=
  bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse (rangeHomotopyEquiv c)
    (zeroSection c) (rangeHomotopyEquiv_zeroSection c) s

def domainBoundaryInclusion {P : Set X} (hP : Set.range e ⊆ P) : C(B, P) :=
  ⟨fun s => ⟨e s, hP ⟨s, rfl⟩⟩, c.continuous_e.subtype_mk _⟩

end RauzyN4.TerminalCollarPrimitives
