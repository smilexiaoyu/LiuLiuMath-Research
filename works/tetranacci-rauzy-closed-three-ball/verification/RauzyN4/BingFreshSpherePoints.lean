import RauzyN4.BingSphereImageRigidity
import Mathlib.Topology.MetricSpace.Perfect

/-!
  Fresh parameter points on the round two-sphere.

  This is the small relative-choice lemma used by the controlled continuation
  argument.  The sphere is a connected nontrivial T1 space, hence a perfect
  space; therefore every neighbourhood of a parameter contains infinitely
  many sphere parameters and in particular one outside any prescribed finite
  protection set.
-/

noncomputable section

open Set Filter Metric Topology

namespace RauzyN4.BingFreshSpherePoints

set_option autoImplicit false
set_option Elab.async false

abbrev E := BingSphereE3
abbrev S2 := BingSphereS2

/-- Every neighbourhood of a unit-sphere parameter contains a fresh point
    outside any finite protection set. -/
theorem exists_fresh_parameter (p : S2) {U : Set S2} (hU : U ∈ 𝓝 p)
    (F : Finset S2) : ∃ x ∈ U, x ∉ F := by
  let _ : ConnectedSpace S2 := by
    apply isConnected_iff_connectedSpace.mp
    have hdim : 1 < Module.rank ℝ E := by
      rw [← Module.finrank_eq_rank]
      norm_num
    exact isConnected_sphere hdim (0 : E) (by norm_num)
  let _ : Nontrivial S2 :=
    ⟨⟨p, -p, ne_neg_of_mem_unit_sphere ℝ p⟩⟩
  have hInf : U.Infinite := infinite_of_mem_nhds p hU
  obtain ⟨x, hxU, hxF⟩ := hInf.exists_notMem_finset F
  exact ⟨x, hxU, by simpa using hxF⟩

end RauzyN4.BingFreshSpherePoints

