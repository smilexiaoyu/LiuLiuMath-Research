import RauzyN4.OriginalFaithfulSlabGeometry
import Mathlib.Topology.LocallyFinite

/-! The consecutive actual slabs of one and the same faithful system form
an exact locally finite closed cover of its actual tail. No product or
completion assumption is used in this module. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology

namespace RauzyN4.OriginalFaithfulEndSystem
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

theorem System.closedTailWithin_antitone (d : System O hO p hp) (i : Index O) :
    Antitone (fun j => d.closedTailWithin j i) :=
  fun _ _ hjk => closure_mono (Set.preimage_mono (d.tail_antitone i hjk))

theorem System.earlyBoundaryWithin_subset_slab (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.boundaryWithin j i ⊆ d.slabWithin j k i := by
  intro x hx
  apply (d.slabWithin_closed j k i).frontier_subset
  rw [d.slabWithin_frontier hjk i]
  exact Or.inl hx

theorem System.lateBoundaryWithin_subset_slab (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.boundaryWithin k i ⊆ d.slabWithin j k i := by
  intro x hx
  apply (d.slabWithin_closed j k i).frontier_subset
  rw [d.slabWithin_frontier hjk i]
  exact Or.inr hx

theorem System.adjacentSlabsWithin_inter (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    d.slabWithin j (j + 1) i ∩ d.slabWithin (j + 1) (j + 1 + 1) i =
      d.boundaryWithin (j + 1) i := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (d.slabWithin_inter (Nat.lt_succ_self j) i).subset ⟨hx.1, hx.2.1⟩
  · intro x hx
    exact ⟨d.lateBoundaryWithin_subset_slab (Nat.lt_succ_self j) i hx,
      d.earlyBoundaryWithin_subset_slab (Nat.lt_succ_self (j + 1)) i hx⟩

theorem System.slabsWithin_disjoint_of_gap (d : System O hO p hp)
    {m n : ℕ} (hmn : m + 1 < n) (i : Index O) :
    Disjoint (d.slabWithin m (m + 1) i) (d.slabWithin n (n + 1) i) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hx.2 (d.strict_tail_nesting hmn i hy.1)

theorem System.adjacentSlabsWithin_union (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    (⋃ n, d.slabWithin (j + n) (j + n + 1) i) = d.closedTailWithin j i := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact d.closedTailWithin_antitone i (Nat.le_add_right j n) hn.1
  · intro x hx
    have finite_cover : ∀ N : ℕ, x ∉ d.closedTailWithin (j + N) i →
        ∃ n : ℕ, n < N ∧ x ∈ d.slabWithin (j + n) (j + n + 1) i := by
      intro N
      induction N with
      | zero =>
        intro hn
        exact False.elim (hn (by simpa using hx))
      | succ N ih =>
        intro hn
        by_cases he : x ∈ d.closedTailWithin (j + N) i
        · refine ⟨N, Nat.lt_succ_self N, he, ?_⟩
          intro ht
          apply hn
          change x ∈ closure (d.openTailWithin (j + N.succ) i)
          simpa only [Nat.add_succ, Nat.add_zero] using subset_closure ht
        · obtain ⟨n, hlt, hm⟩ := ih he
          exact ⟨n, hlt.trans (Nat.lt_succ_self N), hm⟩
    obtain ⟨N, hN⟩ := d.closed_tails_eventually_avoid_compact
      {x.val} isCompact_singleton (singleton_subset_iff.mpr x.property)
    have he : x ∉ d.closedTailWithin (j + N) i := by
      intro ht
      exact disjoint_left.mp (hN (j + N) (Nat.le_add_left N j) i)
        (mem_singleton x.val) ⟨x, ht, rfl⟩
    obtain ⟨n, _, hn⟩ := finite_cover N he
    exact mem_iUnion.mpr ⟨n, hn⟩

theorem System.adjacentSlabsWithin_locallyFinite (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    LocallyFinite (fun n => d.slabWithin (j + n) (j + n + 1) i) := by
  intro x
  obtain ⟨N, hN⟩ := d.closed_tails_eventually_avoid_compact
    {x.val} isCompact_singleton (singleton_subset_iff.mpr x.property)
  have hx : x ∉ d.closedTailWithin N i := by
    intro ht
    exact disjoint_left.mp (hN N le_rfl i) (mem_singleton x.val) ⟨x, ht, rfl⟩
  refine ⟨(d.closedTailWithin N i)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx, ?_⟩
  apply (Set.finite_Iio N).subset
  intro n hn
  by_contra hnot
  obtain ⟨y, hy, hny⟩ := hn
  have hNn : N ≤ j + n := (not_lt.mp hnot).trans (Nat.le_add_left n j)
  exact hny (d.closedTailWithin_antitone i hNn hy.1)

end RauzyN4.OriginalFaithfulEndSystem
