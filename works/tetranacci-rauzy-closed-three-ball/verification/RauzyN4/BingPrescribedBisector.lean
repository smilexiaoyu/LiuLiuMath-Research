import Batteries.Tactic.OpenPrivate
import RauzyN4.BingBisectedTerminalCells

noncomputable section

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPrescribedBisector

open BingBisectedTerminalCells (E)
open BingClosedCellSuccessor (BoundaryMatching)
open private side common_cells_at_height from RauzyN4.BingBisectedTerminalCells

set_option autoImplicit false
set_option Elab.async false

private theorem exists_height_through (o a b : E) :
    ∃ L : E →L[ℝ] ℝ, L ≠ 0 ∧ L a = L o ∧ L b = L o := by
  let v : Fin 2 → E := ![a - o, b - o]
  let K := Submodule.span ℝ (range v)
  have hrank : Module.finrank ℝ K ≤ 2 := by
    simpa [K, Set.finrank] using (finrank_range_le_card (R := ℝ) v)
  have htop : K ≠ ⊤ := by
    intro h
    have hdim : Module.finrank ℝ E = 3 := by simp
    rw [h, finrank_top, hdim] at hrank
    omega
  have horth : K.orthogonal ≠ ⊥ := fun h => htop (K.orthogonal_eq_bot_iff.mp h)
  obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  let L : E →L[ℝ] ℝ := innerSL ℝ u
  refine ⟨L, ?_, ?_, ?_⟩
  · intro h
    have hh := congrArg (fun f : E →L[ℝ] ℝ => f u) h
    exact hn ((inner_self_eq_zero (𝕜 := ℝ)).mp (by simpa [L, innerSL_apply_apply] using hh))
  · apply sub_eq_zero.mp
    rw [← map_sub]
    have ha : a - o ∈ K := Submodule.subset_span (mem_range_self (0 : Fin 2))
    exact Submodule.inner_left_of_mem_orthogonal ha hu
  · apply sub_eq_zero.mp
    rw [← map_sub]
    have hb : b - o ∈ K := Submodule.subset_span (mem_range_self (1 : Fin 2))
    exact Submodule.inner_left_of_mem_orthogonal hb hu

/-- A plane through the interior point and the two marks gives the same two
cells for every matching of convex polyhedral boundaries enclosing that point. -/
theorem marked_window {W : Set E} {o a b : E} (hW : IsHPolytope W)
    (ho : o ∈ interior W) (ha : a ∈ W) (hb : b ∈ W) :
    ∃ C : Bool → Set E, (⋃ i, C i) = W ∧ IsPLBall 2 (C false ∩ C true) ∧
      a ∈ C false ∩ C true ∧ b ∈ C false ∩ C true ∧
      ∀ P Q : Set E, IsHPolytope P → IsHPolytope Q →
        P ⊆ interior W → Q ⊆ interior W → o ∈ interior P → o ∈ interior Q →
        Nonempty (BoundaryMatching C (frontier P) (frontier Q)) := by
  obtain ⟨L, hL, hLa, hLb⟩ := exists_height_through o a b
  let C (i : Bool) := W ∩ side L o i
  have face : C false ∩ C true = W ∩ {x | L x = L o} := by
    ext x
    change ((x ∈ W ∧ L x ≤ L o) ∧ (x ∈ W ∧ L o ≤ L x)) ↔ (x ∈ W ∧ L x = L o)
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1, h.2.le⟩, h.1, h.2.ge⟩⟩
  have cover : (⋃ i, C i) = W := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    rcases le_total (L x) (L o) with h | h
    · exact mem_iUnion.mpr ⟨false, hx, h⟩
    · exact mem_iUnion.mpr ⟨true, hx, h⟩
  have hLin : L.toLinearMap ≠ 0 :=
    fun h => hL (by ext x; exact LinearMap.congr_fun h x)
  have hball : IsPLBall 2 (C false ∩ C true) := by
    rw [face]
    exact hW.isPLBall_inter_fiber (by simp : Module.finrank ℝ E = 2 + 1)
      L.toLinearMap hLin ⟨o, ho, rfl⟩
  exact ⟨C, cover, hball, face.symm ▸ ⟨ha, hLa⟩, face.symm ▸ ⟨hb, hLb⟩,
    common_cells_at_height hW L hL ho⟩

end RauzyN4.BingPrescribedBisector
