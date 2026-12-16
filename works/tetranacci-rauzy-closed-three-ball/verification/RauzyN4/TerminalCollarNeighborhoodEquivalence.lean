import RauzyN4.TerminalCollarPrimitives
import Mathlib.Topology.Homotopy.Equiv

/-!
The actual collar neighbourhood deformation retracts to its closed side.
The homotopy moves only the real collar coordinate and fixes that side
pointwise.  This supplies a genuine homotopy equivalence, beyond the
previously proved retraction left inverse.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.TerminalCollarNeighborhoodEquivalence

open TerminalCollarPrimitives

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : ThreeManifold.TwoSidedCollar e)

private def pushValue (K : Set X)
    (q : unitInterval × domainNeighborhood c K) : X := by
  classical
  exact if hx : q.2.val ∈ c.range then
    let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    c.toFun (p.1, (1 - q.1.val) * p.2 + q.1.val * min p.2 0)
  else q.2.val

private theorem pushValue_eq_of_mem {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (q : unitInterval × domainNeighborhood c K) (hq : q.2.val ∈ K) :
    pushValue c K q = q.2.val := by
  classical
  unfold pushValue
  split_ifs with hx
  · let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    have hp : c.toFun p = q.2.val :=
      congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨q.2.val, hx⟩)
    have ht : p.2 ≤ 0 := (hside p).mp (hp.symm ▸ hq)
    change c.toFun (p.1, (1 - q.1.val) * p.2 + q.1.val * min p.2 0) = q.2.val
    rw [min_eq_left ht]
    have he : (1 - q.1.val) * p.2 + q.1.val * p.2 = p.2 := by ring
    rw [he]
    exact hp
  · rfl

private theorem continuous_pushValue {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    Continuous (pushValue c K) := by
  let A : Set (unitInterval × domainNeighborhood c K) :=
    (fun q => q.2.val) ⁻¹' interior K
  let C : Set (unitInterval × domainNeighborhood c K) :=
    (fun q => q.2.val) ⁻¹' c.range
  have hv : Continuous (fun q : unitInterval × domainNeighborhood c K => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hA : IsOpen A := isOpen_interior.preimage hv
  have hC : IsOpen C := c.isOpen_range.preimage hv
  have hcover : A ∪ C = univ := eq_univ_of_forall fun q => q.2.property
  rw [← continuousOn_univ, ← hcover, continuousOn_union_iff_of_isOpen hA hC]
  constructor
  · exact hv.continuousOn.congr
      (fun q hq => pushValue_eq_of_mem c hside q (interior_subset hq))
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : C → c.range := fun q => ⟨q.val.2.val, q.property⟩
    have hj : Continuous j := (hv.comp continuous_subtype_val).subtype_mk _
    have hp := c.homeomorphRange.symm.continuous.comp hj
    have ht : Continuous (fun q : C => q.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hg : Continuous (fun q : C => c.toFun ((c.homeomorphRange.symm (j q)).1,
        (1 - q.val.1.val) * (c.homeomorphRange.symm (j q)).2 +
          q.val.1.val * min (c.homeomorphRange.symm (j q)).2 0)) :=
      c.isOpenEmbedding_toFun.continuous.comp
        ((continuous_fst.comp hp).prodMk
          (((continuous_const.sub ht).mul (continuous_snd.comp hp)).add
            (ht.mul ((continuous_snd.comp hp).min continuous_const))))
    exact hg.congr fun q => by
      classical
      change _ = pushValue c K q.val
      unfold pushValue
      rw [dif_pos (show q.val.2.val ∈ c.range from q.property)]

private theorem pushValue_mem (K : Set X)
    (q : unitInterval × domainNeighborhood c K) :
    pushValue c K q ∈ domainNeighborhood c K := by
  classical
  unfold pushValue
  split_ifs with hx
  · exact Or.inr ⟨_, rfl⟩
  · exact q.2.property

private theorem pushValue_zero (K : Set X) (x : domainNeighborhood c K) :
    pushValue c K (0, x) = x.val := by
  classical
  unfold pushValue
  split_ifs with hx
  · change c.toFun ((c.homeomorphRange.symm ⟨x.val, hx⟩).1,
      (1 - (0 : ℝ)) * (c.homeomorphRange.symm ⟨x.val, hx⟩).2 +
        (0 : ℝ) * min (c.homeomorphRange.symm ⟨x.val, hx⟩).2 0) = x.val
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨x.val, hx⟩)
  · rfl

private theorem pushValue_one {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (x : domainNeighborhood c K) :
    pushValue c K (1, x) = (domainRetraction c hside x).val := by
  classical
  change (if hx : x.val ∈ c.range then
    let p := c.homeomorphRange.symm ⟨x.val, hx⟩
    c.toFun (p.1, (1 - (1 : ℝ)) * p.2 + (1 : ℝ) * min p.2 0)
    else x.val) =
      (if hx : x.val ∈ c.range then
        let p := c.homeomorphRange.symm ⟨x.val, hx⟩
        c.toFun (p.1, min p.2 0)
      else x.val)
  split_ifs <;> simp

/-- The forward map is the same actual collar retraction; the inverse
is the literal closed-side inclusion into its collar neighbourhood. -/
def domainHomotopyEquiv {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    domainNeighborhood c K ≃ₕ K := by
  let r := domainRetraction c hside
  let j := domainInclusion c hK hfront
  have hN : (ContinuousMap.id (domainNeighborhood c K)).Homotopic (j.comp r) := by
    refine ⟨{
      toFun := fun q => ⟨pushValue c K q, pushValue_mem c K q⟩
      continuous_toFun := (continuous_pushValue c hside).subtype_mk _
      map_zero_left := fun x => Subtype.ext (pushValue_zero c K x)
      map_one_left := fun x => Subtype.ext (pushValue_one c hside x)
    }⟩
  have hrj : r.comp j = ContinuousMap.id K :=
    ContinuousMap.ext (domainRetraction_leftInverse c hK hfront hside)
  refine ⟨r, j, hN.symm, ?_⟩
  rw [hrj]

theorem domainInclusion_pi1_bijective {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) (x : K) :
    Function.Bijective (FundamentalGroup.map (domainInclusion c hK hfront) x) :=
  bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
    (domainHomotopyEquiv c hK hfront hside) (domainInclusion c hK hfront)
    (domainRetraction_leftInverse c hK hfront hside) x

theorem domainRetraction_pi1_bijective {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (x : domainNeighborhood c K) :
    Function.Bijective (FundamentalGroup.map (domainRetraction c hside) x) := by
  let h := domainHomotopyEquiv c hK hfront hside
  let μ := fundamentalGroupMulEquivOfHomotopyEquiv h x (h x) rfl
  have he : μ.toMonoidHom = FundamentalGroup.map (domainRetraction c hside) x := by
    apply MonoidHom.ext
    intro g
    exact (DFunLike.congr_fun
      (fundamentalGroupMulEquivOfHomotopyEquiv_toMonoidHom h x (h x) rfl) g).trans
      (by
        rw [FundamentalGroup.mapOfEq_apply]
        exact eq_of_heq (Path.Homotopic.Quotient.cast_heq rfl rfl))
  rw [← he]
  exact μ.bijective

end RauzyN4.TerminalCollarNeighborhoodEquivalence
