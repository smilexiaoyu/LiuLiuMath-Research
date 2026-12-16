import RauzyN4.ActualNonseparatingHandle
import Mathlib.Topology.Connected.Clopen

/-! The overlap of the SAME actual restored-handle cover consists of two
contractible prism bands.  Its based fundamental groups are therefore
trivial.  This strengthens the old generation-only cover data without
changing the accepted actual cover. -/

noncomputable section
open Set Topology Function
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.ActualTwoEndedOverlapGroups
open ExteriorHandlePi1 TwoEndedPrismRetraction TwoEndedPrismCover
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

universe u v

/-- Every based loop remains in the clopen subset containing its basepoint.
This is an actual inclusion-surjectivity statement, proved by lifting the
original loop pointwise into that same subset. -/
theorem inclusion_surjective_of_clopen {X : Type u} [TopologicalSpace X]
    (A : Set X) (hA : IsClopen A) (b : A) :
    Surjective (FundamentalGroup.map (subsetToAmbient A) b) := by
  intro g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
    have hpA : Set.range p ⊆ A :=
      (isConnected_range p.continuous).isPreconnected.subset_isClopen hA
        ⟨b.val, ⟨0, p.source⟩, b.property⟩
    let q : Path b b := {
      toFun := fun t => ⟨p t, hpA ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
    refine ⟨Path.Homotopic.Quotient.mk q, ?_⟩
    change Path.Homotopic.Quotient.mk (q.map continuous_subtype_val) =
      Path.Homotopic.Quotient.mk p
    congr 1

theorem fundamentalGroup_subsingleton_of_clopen {X : Type u} [TopologicalSpace X]
    (A : Set X) (hA : IsClopen A) [SimplyConnectedSpace A] (b : A) :
    Subsingleton (FundamentalGroup X ((subsetToAmbient A) b)) := by
  have hs := inclusion_surjective_of_clopen A hA b
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨c, rfl⟩ := hs y
  exact congrArg _ (Subsingleton.elim a c)

theorem isOpen_prismBand_preimage {Y : Type u} [TopologicalSpace Y]
    {B : Set Y} (e : HandlePrism ≃ₜ B) {Z : Type v} [TopologicalSpace Z]
    (f : C(Z, B)) (a b : ℝ) :
    IsOpen {z : Z | (f z : Y) ∈ prismBand e a b} := by
  let q : C(Z, HandlePrism) :=
    (⟨e.symm, e.symm.continuous⟩ : C(B, HandlePrism)).comp f
  have he : {z : Z | (f z : Y) ∈ prismBand e a b} =
      q ⁻¹' {p : HandlePrism | a < (p.1 : ℝ) ∧ (p.1 : ℝ) < b} := by
    ext z
    have hz : (e (q z) : Y) = (f z : Y) :=
      congrArg Subtype.val (e.apply_symm_apply (f z))
    simpa only [Set.mem_setOf_eq, Set.mem_preimage, hz] using
      mem_prismBand_iff e a b (q z)
  rw [he]
  apply IsOpen.preimage q.continuous
  exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)

/-- Each overlap group is proved trivial from the two explicit bands of
the same prism, including arbitrary basepoints in either band. -/
theorem actual_overlap_groups_trivial {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {C B N : Set Y} (e : HandlePrism ≃ₜ B) (hC : IsClosed C) (hB : IsClosed B)
    (hcover : C ∪ B = N)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) :
    let d := actualTwoEndedCover e hC hB hcover hends
    ∀ z : ↑(d.outer ∩ d.inner),
      Subsingleton (FundamentalGroup ↑(d.outer ∩ d.inner) z) := by
  let U : Set N := window N (twoEndedPrismExtension C e)
  let V : Set N := window N (prismBand e 0 1)
  let O : Set N := U ∩ V
  let B₀ : Set N := window N (prismBand e 0 (1/3))
  let B₁ : Set N := window N (prismBand e (2/3) 1)
  have hOB : ∀ z : O, (z.val : Y) ∈ B :=
    fun z => prismBand_subset e 0 1 z.property.2
  let f : C(O, B) := {
    toFun := fun z => ⟨(z.val : Y), hOB z⟩
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let A₀ : Set O := {z | z.val ∈ B₀}
  let A₁ : Set O := {z | z.val ∈ B₁}
  have hA₀ : IsOpen A₀ := isOpen_prismBand_preimage e f 0 (1/3)
  have hA₁ : IsOpen A₁ := isOpen_prismBand_preimage e f (2/3) 1
  have hO : O = B₀ ∪ B₁ := overlap_eq_two_bands e hends
  have hB₀O : B₀ ⊆ O := Set.subset_union_left.trans hO.symm.subset
  have hB₁O : B₁ ⊆ O := Set.subset_union_right.trans hO.symm.subset
  have hdis : Disjoint A₀ A₁ := by
    apply Set.disjoint_left.mpr
    intro z hz₀ hz₁
    obtain ⟨p, hp, hpz⟩ := hz₀
    obtain ⟨q, hq, hqz⟩ := hz₁
    have hpq : p = q := e.injective (Subtype.ext (hpz.trans hqz.symm))
    subst q
    change (0 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1/3 at hp
    change (2/3 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 at hq
    linarith [hp.2, hq.1]
  have hcompl : A₀ᶜ = A₁ := by
    ext z
    constructor
    · intro hz
      exact (hO.subset z.property).resolve_left hz
    · intro hz₁ hz₀
      exact Set.disjoint_left.mp hdis hz₀ hz₁
  have hcl₀ : IsClopen A₀ := by
    refine ⟨?_, hA₀⟩
    apply isOpen_compl_iff.mp
    rw [hcompl]
    exact hA₁
  have hcl₁ : IsClopen A₁ := hcompl ▸ hcl₀.compl
  have hBN : B ⊆ N := Set.subset_union_right.trans hcover.subset
  letI : ContractibleSpace B₀ := contractibleSpace_bandWindow e hBN 0 (1/3)
    (by norm_num) (by norm_num) (by norm_num)
  letI : ContractibleSpace B₁ := contractibleSpace_bandWindow e hBN (2/3) 1
    (by norm_num) (by norm_num) (by norm_num)
  letI : ContractibleSpace A₀ := (carrierWindowHomeomorph hB₀O).symm.contractibleSpace
  letI : ContractibleSpace A₁ := (carrierWindowHomeomorph hB₁O).symm.contractibleSpace
  letI : SimplyConnectedSpace A₀ := SimplyConnectedSpace.ofContractible _
  letI : SimplyConnectedSpace A₁ := SimplyConnectedSpace.ofContractible _
  change ∀ z : O, Subsingleton (FundamentalGroup O z)
  intro z
  rcases hO.subset z.property with hz₀ | hz₁
  · exact fundamentalGroup_subsingleton_of_clopen A₀ hcl₀ ⟨z, hz₀⟩
  · exact fundamentalGroup_subsingleton_of_clopen A₁ hcl₁ ⟨z, hz₁⟩

end RauzyN4.ActualTwoEndedOverlapGroups
