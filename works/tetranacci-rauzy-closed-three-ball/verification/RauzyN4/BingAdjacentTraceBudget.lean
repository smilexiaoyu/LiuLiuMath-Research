import RauzyN4.BingActualAdjacentRimEdges
import RauzyN4.BingFaceRowEnvelope
import RauzyN4.BingCommonSupportRealization

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingAdjacentTraceBudget

open BingRadialSuccessor (E)
open BingMovingFaceMesh (MovingFaces simplex)
open BingSharedFacePhysical (PhysicalWitness face)
open BingClosedCellSuccessor (BoundaryMatching)
open BingMovingFaceEdges (rimEdges)
open BingActualRimLocalMaps (EdgeRealization)
set_option autoImplicit false
set_option Elab.async false

/-- A pair of source edges and both of their whole images fit the same
sample bound at their common vertex. -/
theorem two_row_diameter {H : E ≃ₜ E} {W J L : Set E} {φ : E → E} {τ : ℝ}
    {R Q : BingMovingFaceMesh.Complex} (rows : MovingFaces H W J L φ τ R Q)
    {s t : Finset E} (hs : s ∈ R.faces) (ht : t ∈ R.faces) {x : E}
    (hx : x ∈ simplex s) (hy : x ∈ simplex t) :
    diam ((simplex s ∪ simplex t) ∪ φ '' (simplex s ∪ simplex t)) < dist (φ x) x + τ/2 := by
  let X := simplex s ∪ simplex t
  let a := max (diam (simplex s)) (diam (simplex t))
  let b := max (diam (φ '' simplex s)) (diam (φ '' simplex t))
  let r := max a b
  obtain ⟨s₀,_,s₁,_⟩ := rows.small s hs
  obtain ⟨t₀,_,t₁,_⟩ := rows.small t ht
  have hr : r < τ/4 := max_lt (max_lt s₀ t₀) (max_lt s₁ t₁)
  have hcompact (v : Finset E) (hv : v ∈ R.faces) :
      IsCompact (simplex v) ∧ IsCompact (φ '' simplex v) := by
    obtain ⟨v',hv',_,him⟩ := rows.image_row v hv
    rw [him]
    exact ⟨(isPolyhedron_convexHull_of_affineIndependent v (R.indep hv)).isCompact,
      (isPolyhedron_convexHull_of_affineIndependent v' (Q.indep hv')).isCompact⟩
  obtain ⟨pcs,qcs⟩ := hcompact s hs
  obtain ⟨pct,qct⟩ := hcompact t ht
  have source (z : E) (hz : z ∈ X) : dist z x ≤ r := by
    rcases hz with inside | inside
    · exact (dist_le_diam_of_mem pcs.isBounded inside hx).trans
        ((le_max_left _ _).trans (le_max_left a b))
    · exact (dist_le_diam_of_mem pct.isBounded inside hy).trans
        ((le_max_right _ _).trans (le_max_left a b))
  have target (z : E) (hz : z ∈ φ '' X) : dist z (φ x) ≤ r := by
    obtain ⟨p,hp,rfl⟩ := hz
    rcases hp with inside | inside
    · exact (dist_le_diam_of_mem qcs.isBounded (mem_image_of_mem φ inside) (mem_image_of_mem φ hx)).trans
        ((le_max_left _ _).trans (le_max_right a b))
    · exact (dist_le_diam_of_mem qct.isBounded (mem_image_of_mem φ inside) (mem_image_of_mem φ hy)).trans
        ((le_max_right _ _).trans (le_max_right a b))
  have hr₀ : 0 ≤ r := (dist_nonneg (x := x) (y := x)).trans (source x (Or.inl hx))
  have between {y z : E} {u v : E} (h₁ : dist y u ≤ r) (h₂ : dist z v ≤ r) :
      dist y z ≤ dist u v + 2*r := by
    have h := dist_triangle_right y z u
    linarith [dist_triangle_right z u v,dist_comm v u]
  apply lt_of_le_of_lt (diam_le_of_forall_dist_le (show 0 ≤ dist (φ x) x + 2*r by positivity) ?_)
  · linarith
  · intro y hy z hz
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · have u := between (source y hy) (source z hz)
      rw [dist_self,zero_add] at u
      linarith [dist_nonneg (x := φ x) (y := x)]
    · simpa only [dist_comm x (φ x)] using between (source y hy) (target z hz)
    · exact between (target y hy) (source z hz)
    · have u := between (target y hy) (target z hz)
      rw [dist_self,zero_add] at u
      linarith [dist_nonneg (x := φ x) (y := x)]

/-- Entire traces on a small boundary-fixed disk have a concrete failure
point if either chart diameter of the disk is smaller than that of the rim. -/
theorem uncovered_trace_point {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) {X B : Set E} {f : E → E}
    (e : EdgeRealization (face C) (Outer ∩ face C) X B (m₁.boundary false) f)
    (hit : ((S ∩ face C) ∩ B).Nonempty) (H : E ≃ₜ E)
    (small : diam B < diam (S ∩ face C) ∨ diam (H.symm '' B) < diam (H.symm '' (S ∩ face C))) :
    ∃ z ∈ (S ∩ face C) ∩ B, f z ∉ T ∩ face C := by
  by_contra! all
  have inside := BingCommonSupportRealization.entire_trace_forces_entire_rim p e hit all
  rcases small with phys | inv
  · exact (not_lt_of_ge (diam_mono inside e.patch.compact.isBounded)) phys
  · exact (not_lt_of_ge (diam_mono (image_mono inside) (e.patch.compact.image H.symm.continuous).isBounded)) inv

end RauzyN4.BingAdjacentTraceBudget
