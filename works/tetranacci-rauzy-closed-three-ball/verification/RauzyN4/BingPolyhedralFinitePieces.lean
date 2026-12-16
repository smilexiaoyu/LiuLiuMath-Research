import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedra
import Mathlib.Analysis.Convex.PathConnected

/-!
Research candidate; native elaboration and foundation audit are pending.

A polyhedron is, by its actual finite-polytope definition, covered by
finitely many compact preconnected polyhedral pieces. Empty polyhedra
and empty pieces are allowed. No component decomposition is assumed.
-/

noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPolyhedralFinitePieces

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Extract a genuine finite compact preconnected cover from the actual
finite-polytope definition, with an explicit finite ordinal index. -/
theorem exists_finite_compact_preconnected_polyhedral_cover
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolyhedron P) :
    ∃ (n : ℕ) (pieces : Fin n → Set E),
      (∀ i, IsCompact (pieces i) ∧ IsPreconnected (pieces i) ∧
        IsPolyhedron (pieces i)) ∧ P = ⋃ i, pieces i := by
  classical
  obtain ⟨ι, hι, C, hC, hcover⟩ := hP
  letI : Finite ι := hι
  letI : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, C ∘ e, ?_, ?_⟩
  · intro i
    exact ⟨(hC (e i)).isCompact, (hC (e i)).convex.isPreconnected,
      (hC (e i)).isPolyhedron⟩
  · rw [hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e.symm i, by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e i, hi⟩

end RauzyN4.BingPolyhedralFinitePieces
