import RauzyN4.BingFinitePatchGluing
import RauzyN4.BingAmbientLimit
import Mathlib.Tactic

/-!
Unverified continuation research. This file has not been run through Lean.
Actual local ambient maps and disjoint closed supports are supplied here;
the global ambient map and its inverse are constructed by finite closed
pasting. Global displacement is controlled by one support at each point,
so the bound does not grow with the number of disjoint patches.
This does not produce the original sphere's compatible contact geometry.
-/

noncomputable section
open Set Topology Metric Classical
open scoped ContinuousMap

namespace RauzyN4.BingFiniteAmbientAssembly

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem exists_continuous_map_of_disjoint_supported_maps
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (P : I → Set X) (hP : ∀ i, IsClosed (P i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (q : I → C(X, X)) (hfix : ∀ i, EqOn (q i) id (interior (P i))ᶜ) :
    ∃ F : C(X, X),
      EqOn F id (⋃ i, interior (P i))ᶜ ∧ ∀ i, EqOn F (q i) (P i) := by
  let R : Set X := (⋃ i, interior (P i))ᶜ
  let A : Option I → Set X := fun i => i.elim R P
  let f : Option I → X → X := fun i => i.elim id (fun j => q j)
  have hR : IsClosed R := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
  have hcov : ∀ x, ∃ i, x ∈ A i := by
    intro x
    by_cases hx : x ∈ R
    · exact ⟨none, hx⟩
    · have hx' : x ∈ ⋃ i, interior (P i) := not_not.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      exact ⟨some i, interior_subset hi⟩
  have hcl : ∀ i, IsClosed (A i) := by
    intro i
    cases i with
    | none => exact hR
    | some i => exact hP i
  have hct : ∀ i, ContinuousOn (f i) (A i) := by
    intro i
    cases i with
    | none => exact continuous_id.continuousOn
    | some i => exact (q i).continuous.continuousOn
  have hag : ∀ i j, EqOn (f i) (f j) (A i ∩ A j) := by
    intro i j x hx
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        exact (hfix j (fun hj => hx.1 (mem_iUnion.mpr ⟨j, hj⟩))).symm
    | some i =>
      cases j with
      | none => exact hfix i (fun hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩))
      | some j =>
        by_cases hij : i = j
        · subst j
          rfl
        · exact (disjoint_left.mp (hdisj i j hij) hx.1 hx.2).elim
  let F := BingFinitePatchGluing.glue A hcov f hcl hct hag
  refine ⟨F, ?_, ?_⟩
  · exact fun x hx => BingFinitePatchGluing.glue_eq A hcov f hcl hct hag none hx
  · exact fun i x hx => BingFinitePatchGluing.glue_eq A hcov f hcl hct hag (some i) hx

private theorem inverse_fixed_on_fixed_set
    {X : Type*} [TopologicalSpace X] (q : X ≃ₜ X) {S : Set X}
    (hfix : EqOn q id S) : EqOn q.symm id S := by
  intro x hx
  apply q.injective
  simpa only [Homeomorph.apply_symm_apply, id_eq] using (hfix hx).symm

private theorem maps_support_of_fixed_complement
    {X : Type*} [TopologicalSpace X] (q : X ≃ₜ X) {P : Set X}
    (hfix : EqOn q id Pᶜ) : MapsTo q P P := by
  intro x hx
  by_contra hnot
  have heq : q x = x := q.injective (hfix hnot)
  exact hnot (heq.symm ▸ hx)

/-- Assemble finitely many actual ambient maps in disjoint closed supports.
Both directions of the final ambient homeomorphism retain the exact local
maps, and the full complement of the interiors is fixed pointwise. -/
theorem exists_homeomorph_of_disjoint_supported_homeomorphs
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (P : I → Set X) (hP : ∀ i, IsClosed (P i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (q : I → X ≃ₜ X) (hfix : ∀ i, EqOn (q i) id (interior (P i))ᶜ) :
    ∃ Q : X ≃ₜ X,
      EqOn Q id (⋃ i, interior (P i))ᶜ ∧
      EqOn Q.symm id (⋃ i, interior (P i))ᶜ ∧
      (∀ i, EqOn Q (q i) (P i)) ∧
      (∀ i, EqOn Q.symm (q i).symm (P i)) := by
  have hinvfix : ∀ i, EqOn (q i).symm id (interior (P i))ᶜ :=
    fun i => inverse_fixed_on_fixed_set (q i) (hfix i)
  have hout : ∀ i, EqOn (q i) id (P i)ᶜ := fun i =>
    (hfix i).mono (compl_subset_compl.mpr interior_subset)
  have hinvout : ∀ i, EqOn (q i).symm id (P i)ᶜ := fun i =>
    (hinvfix i).mono (compl_subset_compl.mpr interior_subset)
  obtain ⟨F, hFfix, hFlocal⟩ := exists_continuous_map_of_disjoint_supported_maps
    P hP hdisj (fun i => ⟨q i, (q i).continuous⟩) hfix
  obtain ⟨G, hGfix, hGlocal⟩ := exists_continuous_map_of_disjoint_supported_maps
    P hP hdisj (fun i => ⟨(q i).symm, (q i).symm.continuous⟩) hinvfix
  change ∀ i, EqOn F (q i) (P i) at hFlocal
  change ∀ i, EqOn G (q i).symm (P i) at hGlocal
  have hleft : Function.LeftInverse G F := by
    intro x
    by_cases hx : x ∈ (⋃ i, interior (P i))ᶜ
    · rw [hFfix hx, id_eq, hGfix hx, id_eq]
    · have hx' : x ∈ ⋃ i, interior (P i) := not_not.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      have hiP := interior_subset hi
      rw [hFlocal i hiP,
        hGlocal i (maps_support_of_fixed_complement (q i) (hout i) hiP)]
      exact (q i).symm_apply_apply x
  have hright : Function.RightInverse G F := by
    intro x
    by_cases hx : x ∈ (⋃ i, interior (P i))ᶜ
    · rw [hGfix hx, id_eq, hFfix hx, id_eq]
    · have hx' : x ∈ ⋃ i, interior (P i) := not_not.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      have hiP := interior_subset hi
      rw [hGlocal i hiP,
        hFlocal i (maps_support_of_fixed_complement (q i).symm (hinvout i) hiP)]
      exact (q i).apply_symm_apply x
  let Q : X ≃ₜ X :=
    { toFun := F
      invFun := G
      left_inv := hleft
      right_inv := hright
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨Q, hFfix, hGfix, hFlocal, hGlocal⟩

/-- Disjoint supports pay a single uniform displacement budget, regardless
of the number of patches. Each inverse estimate uses the actual support
preimage under the supplied current ambient homeomorphism. -/
theorem exists_homeomorph_of_disjoint_supported_homeomorphs_with_control
    {X I : Type*} [MetricSpace X] [Finite I]
    (h : X ≃ₜ X) (P : I → Set X) (hP : ∀ i, IsClosed (P i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (q : I → X ≃ₜ X) (hfix : ∀ i, EqOn (q i) id (interior (P i))ᶜ)
    (hbounded : ∀ i, Bornology.IsBounded (P i))
    (hprebounded : ∀ i, Bornology.IsBounded (h.symm '' P i))
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hdiam : ∀ i, Metric.diam (P i) ≤ epsilon)
    (hprediam : ∀ i, Metric.diam (h.symm '' P i) ≤ epsilon) :
    ∃ Q : X ≃ₜ X,
      EqOn Q id (⋃ i, interior (P i))ᶜ ∧
      (∀ i, EqOn Q (q i) (P i)) ∧
      (∀ x, dist (h x) ((h.trans Q) x) ≤ epsilon) ∧
      (∀ x, dist (h.symm x) ((h.trans Q).symm x) ≤ epsilon) := by
  obtain ⟨Q, hQfix, hQinvfix, hQlocal, hQinvlocal⟩ :=
    exists_homeomorph_of_disjoint_supported_homeomorphs P hP hdisj q hfix
  have hbounds := fun i => BingAmbientLimit.homeomorph_increment_bounds_of_supported_move
    h (q i) (P i) ((hfix i).mono (compl_subset_compl.mpr interior_subset))
      (hbounded i) (hprebounded i)
  refine ⟨Q, hQfix, hQlocal, ?_, ?_⟩
  · intro x
    change dist (h x) (Q (h x)) ≤ epsilon
    by_cases hx : h x ∈ (⋃ i, interior (P i))ᶜ
    · rw [hQfix hx, id_eq, dist_self]
      exact hepsilon
    · have hx' : h x ∈ ⋃ i, interior (P i) := not_not.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      rw [hQlocal i (interior_subset hi)]
      exact ((hbounds i).1 x).trans (hdiam i)
  · intro x
    change dist (h.symm x) (h.symm (Q.symm x)) ≤ epsilon
    by_cases hx : x ∈ (⋃ i, interior (P i))ᶜ
    · rw [hQinvfix hx, id_eq, dist_self]
      exact hepsilon
    · have hx' : x ∈ ⋃ i, interior (P i) := not_not.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      rw [hQinvlocal i (interior_subset hi)]
      exact ((hbounds i).2 x).trans (hprediam i)

end RauzyN4.BingFiniteAmbientAssembly
