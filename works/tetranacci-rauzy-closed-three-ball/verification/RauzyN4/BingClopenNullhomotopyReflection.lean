import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
import Mathlib.Topology.Clopen
import Mathlib.Topology.Connected.Basic

/-!
Research candidate; native elaboration and foundation audit are pending.

A free-circle nullhomotopy in B restricts to an actual clopen subspace A
containing the entire starting loop. Each homotopy time-path stays in A;
no nullhomotopy is moved from a large domain into a smaller one without
this proved clopen condition. The geometric compression producer pays
that condition separately from its actual retained and discarded disks.
-/

noncomputable section
open Set
open scoped ContinuousMap

namespace RauzyN4.BingClopenNullhomotopyReflection

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Inclusion of an actual relatively clopen subspace reflects free-circle
nullhomotopy. The entire time-path of every point of the given homotopy
remains in that subspace. -/
theorem free_loop_nullhomotopic_iff_of_clopen_inclusion
    {X : Type*} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (hclopen : IsClopen (((↑) : ↥B → X) ⁻¹' A))
    (gamma : C(AddCircle (1 : ℝ), ↥A)) :
    ((⟨Set.inclusion hAB, continuous_inclusion hAB⟩ :
      C(↥A, ↥B)).comp gamma).Nullhomotopic ↔ gamma.Nullhomotopic := by
  let j : C(↥A, ↥B) := ⟨Set.inclusion hAB, continuous_inclusion hAB⟩
  change (j.comp gamma).Nullhomotopic ↔ gamma.Nullhomotopic
  constructor
  · rintro ⟨b, ⟨H⟩⟩
    have hmem : ∀ (t : unitInterval) (x : AddCircle (1 : ℝ)),
        (H (t, x) : X) ∈ A := by
      intro t x
      let C : Set unitInterval :=
        (fun s : unitInterval => H (s, x)) ⁻¹' (((↑) : ↥B → X) ⁻¹' A)
      have hC : IsClopen C := hclopen.preimage
        (H.continuous.comp (continuous_id.prodMk continuous_const))
      have hzero : (0 : unitInterval) ∈ C := by
        change (H (0, x) : X) ∈ A
        rw [H.apply_zero]
        exact (gamma x).2
      have hCall : C = univ := by
        rcases isClopen_iff.mp hC with hempty | hall
        · rw [hempty] at hzero
          exact False.elim hzero
        · exact hall
      have ht : t ∈ C := by rw [hCall]; exact mem_univ t
      exact ht
    have hb : (b : X) ∈ A := by
      have h := hmem 1 0
      rw [H.apply_one] at h
      exact h
    let H' : ContinuousMap.Homotopy gamma
        (ContinuousMap.const (AddCircle (1 : ℝ)) (⟨b, hb⟩ : ↥A)) :=
      { toFun := fun p => ⟨H p, hmem p.1 p.2⟩
        continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
        map_zero_left := fun x =>
          Subtype.ext (congrArg (Subtype.val : ↥B → X) (H.apply_zero x))
        map_one_left := fun x =>
          Subtype.ext (congrArg (Subtype.val : ↥B → X) (H.apply_one x)) }
    exact ⟨⟨b, hb⟩, ⟨H'⟩⟩
  · intro h
    exact h.comp_right j

end RauzyN4.BingClopenNullhomotopyReflection
