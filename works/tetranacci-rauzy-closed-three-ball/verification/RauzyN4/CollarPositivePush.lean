import RauzyN4.TerminalCollarPrimitives
import Mathlib.Topology.Homotopy.Equiv

/-!
An explicit positive-time inward push for a compact collared frontier.
The collar can have any number of components.  Every positive time sends
the whole closed side into its ambient interior; time zero is the identity.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.ThreeManifold

namespace RauzyN4.CollarPositivePush

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : TwoSidedCollar e)

private def inwardValue (K : Set X) (q : I × K) : X := by
  classical
  exact if hx : q.2.val ∈ c.range then
    let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    c.toFun (p.1, p.2 - q.1.val * max 0 (1 + p.2))
  else q.2.val

private theorem inwardValue_eq_of_outside_strip {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (q : I × K)
    (hq : q.2.val ∉ c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 0)) :
    inwardValue c K q = q.2.val := by
  classical
  unfold inwardValue
  split_ifs with hx
  · let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    have hp : c.toFun p = q.2.val :=
      congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨q.2.val, hx⟩)
    have ht : p.2 ≤ 0 := (hside p).mp (hp.symm ▸ q.2.property)
    have hlow : p.2 < -1 := by
      by_contra hn
      exact hq ⟨p, ⟨mem_univ _, le_of_not_gt hn, ht⟩, hp⟩
    change c.toFun (p.1, p.2 - q.1.val * max 0 (1 + p.2)) = q.2.val
    rw [max_eq_left (by linarith), mul_zero, sub_zero]
    exact hp
  · rfl

private theorem continuous_inwardValue [CompactSpace B] [T2Space X] {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    Continuous (inwardValue c K) := by
  let D := c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 0)
  have hDc : IsClosed D :=
    ((isCompact_univ.prod isCompact_Icc).image c.isOpenEmbedding_toFun.continuous).isClosed
  let A : Set (I × K) := (fun q => q.2.val) ⁻¹' Dᶜ
  let C : Set (I × K) := (fun q => q.2.val) ⁻¹' c.range
  have hv : Continuous (fun q : I × K => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hA : IsOpen A := hDc.isOpen_compl.preimage hv
  have hC : IsOpen C := c.isOpen_range.preimage hv
  have hcover : A ∪ C = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases hq : q.2.val ∈ D
    · exact Or.inr (image_subset_range _ _ hq)
    · exact Or.inl hq
  rw [← continuousOn_univ, ← hcover, continuousOn_union_iff_of_isOpen hA hC]
  constructor
  · exact hv.continuousOn.congr
      (fun q hq => inwardValue_eq_of_outside_strip c hside q hq)
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : C → c.range := fun q => ⟨q.val.2.val, q.property⟩
    have hj : Continuous j := (hv.comp continuous_subtype_val).subtype_mk _
    have hp := c.homeomorphRange.symm.continuous.comp hj
    have ht : Continuous (fun q : C => q.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hg : Continuous (fun q : C => c.toFun ((c.homeomorphRange.symm (j q)).1,
        (c.homeomorphRange.symm (j q)).2 -
          q.val.1.val * max 0 (1 + (c.homeomorphRange.symm (j q)).2))) :=
      c.isOpenEmbedding_toFun.continuous.comp ((continuous_fst.comp hp).prodMk
        ((continuous_snd.comp hp).sub
          (ht.mul (continuous_const.max (continuous_const.add (continuous_snd.comp hp))))))
    exact hg.congr fun q => by
      classical
      change _ = inwardValue c K q.val
      unfold inwardValue
      rw [dif_pos (show q.val.2.val ∈ c.range from q.property)]

private theorem toFun_mem_interior_of_neg {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (p : B × ℝ) (hp : p.2 < 0) : c.toFun p ∈ interior K := by
  by_contra hi
  obtain ⟨b, hb⟩ := hfront ⟨subset_closure ((hside p).mpr hp.le), hi⟩
  have h := c.isOpenEmbedding_toFun.injective ((c.zero_eq b).trans hb)
  exact (ne_of_lt hp) (congrArg Prod.snd h).symm

private theorem inwardValue_positive {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (t : I) (ht : 0 < t.val) (x : K) :
    inwardValue c K (t, x) ∈ interior K := by
  classical
  unfold inwardValue
  split_ifs with hx
  · let p := c.homeomorphRange.symm ⟨x.val, hx⟩
    have hp : c.toFun p = x.val :=
      congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨x.val, hx⟩)
    have hs : p.2 ≤ 0 := (hside p).mp (hp.symm ▸ x.property)
    apply toFun_mem_interior_of_neg c hfront hside
    change p.2 - t.val * max 0 (1 + p.2) < 0
    by_cases hn : p.2 < 0
    · have hm : 0 ≤ t.val * max 0 (1 + p.2) :=
        mul_nonneg t.property.1 (le_max_left _ _)
      linarith
    · have hz : p.2 = 0 := le_antisymm hs (le_of_not_gt hn)
      rw [hz]
      simpa using (neg_lt_zero.mpr ht)
  · by_contra hi
    obtain ⟨b, hb⟩ := hfront ⟨subset_closure x.property, hi⟩
    exact hx ⟨(b, 0), (c.zero_eq b).trans hb⟩

private theorem inwardValue_zero (K : Set X) (x : K) :
    inwardValue c K (0, x) = x.val := by
  classical
  unfold inwardValue
  split_ifs with hx
  · change c.toFun ((c.homeomorphRange.symm ⟨x.val, hx⟩).1,
      (c.homeomorphRange.symm ⟨x.val, hx⟩).2 -
        (0 : ℝ) * max 0 (1 + (c.homeomorphRange.symm ⟨x.val, hx⟩).2)) = x.val
    simp only [zero_mul, sub_zero]
    exact congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨x.val, hx⟩)
  · rfl

private theorem inwardValue_mem {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) (q : I × K) :
    inwardValue c K q ∈ K := by
  by_cases ht : 0 < q.1.val
  · exact interior_subset (inwardValue_positive c hfront hside q.1 ht q.2)
  · have hz : q.1 = 0 := Subtype.ext (le_antisymm (le_of_not_gt ht) q.1.property.1)
    rw [show q = (0, q.2) from Prod.ext hz rfl, inwardValue_zero]
    exact q.2.property

/-- The explicit push on the same closed side, defined at all times. -/
def inwardMap [CompactSpace B] [T2Space X] {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) : C(I × K, K) :=
  ⟨fun q => ⟨inwardValue c K q, inwardValue_mem c hfront hside q⟩,
    (continuous_inwardValue c hside).subtype_mk _⟩

theorem inwardMap_zero [CompactSpace B] [T2Space X] {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) (x : K) :
    inwardMap c hfront hside (0, x) = x :=
  Subtype.ext (inwardValue_zero c K x)

/-- Every positive time, not only the endpoint time, enters the ambient interior. -/
theorem inwardMap_positive [CompactSpace B] [T2Space X] {K : Set X}
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (t : I) (ht : 0 < t.val) (x : K) :
    (inwardMap c hfront hside (t, x)).val ∈ interior K :=
  inwardValue_positive c hfront hside t ht x

end RauzyN4.CollarPositivePush
