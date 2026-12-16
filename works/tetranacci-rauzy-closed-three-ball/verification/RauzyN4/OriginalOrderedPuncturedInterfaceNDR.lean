import RauzyN4.PuncturedContractibilityInferenceGuard

/-! Actual NDR data for each ordered original deleted-member/interface pair.
No imported cofibration theorem or Mayer--Vietoris result is assumed. -/
noncomputable section
open Set Topology
open scoped unitInterval
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces
set_option autoImplicit false
set_option Elab.async false

variable (D : Plan) (hD : D ∈ plans)
variable (a b : Index D) (hab : a ≠ b) (ha : D.adjacent a b)

include hab ha in
theorem Plan.puncturedInterfaceSet_nonempty :
    (D.puncturedInterfaceSet hD a b).Nonempty := by
  obtain ⟨e⟩ := D.adjacent_punctured_arc (all_plans_checked D hD) a b hab ha
  let z := e ⟨1,by norm_num⟩
  exact ⟨D.puncturedInterfaceInclusion hD a b z,z.property.1⟩

include hab ha in
/-- A continuous interval-valued NDR control function and a global punctured
homotopy. The zero set is EXACTLY the original deleted interface. Points with
control value below one end in it; every interface point stays fixed. -/
theorem Plan.puncturedInterfaceNDR :
    ∃ u : C(({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))),I),
    ∃ K : C(I × ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))),
      ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a)))),
      (∀ x, u x = 0 ↔ x ∈ D.puncturedInterfaceSet hD a b) ∧
      (∀ x, K (0,x) = x) ∧
      (∀ x ∈ D.puncturedInterfaceSet hD a b, ∀ t : I, K (t,x) = x) ∧
      (∀ x, (u x : ℝ) < 1 → K (1,x) ∈ D.puncturedInterfaceSet hD a b) := by
  obtain ⟨K,hK0,hfix,V,hV,hSV,hend⟩ := D.puncturedInterfaceDeformation hD a b hab ha
  let S := D.puncturedInterfaceSet hD a b
  have hS := D.puncturedInterfaceSet_closed hD a b
  have hSn := D.puncturedInterfaceSet_nonempty hD a b hab ha
  obtain ⟨f,hfS,hfV,hfb⟩ := exists_continuous_zero_one_of_isClosed hS
    hV.isClosed_compl (disjoint_compl_right_iff_subset.mpr hSV)
  let u : C(({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))),I) :=
    ⟨fun x => ⟨min 1 (Metric.infDist x S + f x),by
      exact ⟨le_min (by norm_num) (add_nonneg Metric.infDist_nonneg (hfb x).1),
        min_le_left _ _⟩⟩,by fun_prop⟩
  refine ⟨u,K,?_,hK0,hfix,?_⟩
  · intro x
    constructor
    · intro he
      have he' := congrArg Subtype.val he
      change min 1 (Metric.infDist x S + f x) = 0 at he'
      have hsum : Metric.infDist x S + f x = 0 := by
        rcases (min_eq_iff.mp he') with ⟨heq,_⟩ | ⟨heq,_⟩
        · norm_num at heq
        · exact heq
      apply (hS.mem_iff_infDist_zero hSn).mpr
      have hf := (hfb x).1
      have hd : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
      linarith
    · intro hx
      apply Subtype.ext
      change min 1 (Metric.infDist x S + f x) = 0
      rw [Metric.infDist_zero_of_mem hx,hfS hx]
      norm_num
  · intro x hx
    apply hend x
    by_contra hv
    have hf : f x = (1:ℝ) := hfV hv
    have hdist : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
    change min 1 (Metric.infDist x S + f x) < 1 at hx
    rw [hf,min_eq_left (by linarith)] at hx
    exact lt_irrefl _ hx

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
