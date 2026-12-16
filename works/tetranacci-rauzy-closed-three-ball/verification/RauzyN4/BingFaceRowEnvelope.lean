import RauzyN4.BingMovingFaceMesh

/-! The source simplex and its actual image give a compact set whose two
diameters can be estimated from the row displacement, in physical space
and in the inverse chart used at this very step. -/
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFaceRowEnvelope

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingMovingFaceMesh (simplex MovingFaces inverseCost)
open BingSharedFacePhysical (PhysicalWitness face)

set_option autoImplicit false
set_option Elab.async false

def envelope (φ : E → E) (s : Finset E) : Set E := simplex s ∪ φ '' simplex s

structure RowEnvelopeBounds (H : E ≃ₜ E) (φ : E → E) (τ : ℝ) (R : BingMovingFaceMesh.Complex) : Prop where
  compact : ∀ s ∈ R.faces, IsCompact (envelope φ s) ∧ IsCompact (H.symm '' envelope φ s)
  pair_lower : ∀ s ∈ R.faces, ∀ x ∈ envelope φ s, ∀ y ∈ envelope φ s,
    dist y x ≤ diam (envelope φ s) ∧ dist (H.symm x) (H.symm y) ≤ diam (H.symm '' envelope φ s)
  pointwise : ∀ s ∈ R.faces, ∀ x ∈ simplex s,
    (dist (φ x) x ≤ diam (envelope φ s) ∧ diam (envelope φ s) < dist (φ x) x + τ/2) ∧
    (inverseCost H φ x ≤ diam (H.symm '' envelope φ s) ∧
      diam (H.symm '' envelope φ s) < inverseCost H φ x + τ/2)
  fixed_small : ∀ s ∈ R.faces, ∀ x ∈ simplex s, φ x = x →
    diam (envelope φ s) < τ/2 ∧ diam (H.symm '' envelope φ s) < τ/2

/-- Each diameter is within half the row tolerance of the corresponding
actual displacement at *every* point of the source simplex. -/
theorem row_envelope_bounds {H : E ≃ₜ E} {W J L : Set E} {φ : E → E} {τ : ℝ} {R Q : BingMovingFaceMesh.Complex}
    (rows : MovingFaces H W J L φ τ R Q) : RowEnvelopeBounds H φ τ R := by
  have compact (s : Finset E) (hs : s ∈ R.faces) : IsCompact (envelope φ s) := by
    obtain ⟨t,ht,_,himage⟩ := rows.image_row s hs
    unfold envelope
    rw [himage]
    exact (isPolyhedron_convexHull_of_affineIndependent s (R.indep hs)).isCompact.union
      (isPolyhedron_convexHull_of_affineIndependent t (Q.indep ht)).isCompact
  have lower (s : Finset E) (hs : s ∈ R.faces) {x y : E}
      (hx : x ∈ envelope φ s) (hy : y ∈ envelope φ s) :
      dist y x ≤ diam (envelope φ s) ∧ dist (H.symm x) (H.symm y) ≤ diam (H.symm '' envelope φ s) :=
    ⟨dist_le_diam_of_mem (compact s hs).isBounded hy hx,
      dist_le_diam_of_mem ((compact s hs).image H.symm.continuous).isBounded
        (mem_image_of_mem H.symm hx) (mem_image_of_mem H.symm hy)⟩
  have upper (s : Finset E) (hs : s ∈ R.faces) {x : E} (hx : x ∈ simplex s) :
      diam (envelope φ s) < dist (φ x) x + τ/2 ∧
      diam (H.symm '' envelope φ s) < inverseCost H φ x + τ/2 := by
    have hy := mem_image_of_mem φ hx
    obtain ⟨src,srcInv,dst,dstInv⟩ := rows.small s hs
    have physical := Metric.diam_union hx hy
    have inverse := Metric.diam_union (mem_image_of_mem H.symm hx) (mem_image_of_mem H.symm hy)
    constructor
    · unfold envelope
      rw [dist_comm (φ x) x]
      linarith
    · rw [envelope,image_union]
      unfold inverseCost
      linarith
  refine {
    compact := fun s hs => ⟨compact s hs,(compact s hs).image H.symm.continuous⟩
    pair_lower := fun s hs _ hx _ hy => lower s hs hx hy
    pointwise := ?_
    fixed_small := ?_ }
  · intro s hs x hx
    have pay := lower s hs (Or.inl hx) (Or.inr (mem_image_of_mem φ hx))
    have bound := upper s hs hx
    exact ⟨⟨pay.1,bound.1⟩,pay.2,bound.2⟩
  · intro s hs x hx fixed
    simpa only [inverseCost,fixed,dist_self,zero_add] using upper s hs hx

/-- Each point of the actual fixed outer circle is in a row whose entire
source-and-image union is small in both coordinates. -/
theorem actual_perimeter_small_rows {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T} {H : E ≃ₜ E}
    {τ : ℝ} {R Q : BingMovingFaceMesh.Complex} (p : PhysicalWitness C m₀ m₁ Outer)
    (rows : MovingFaces H (face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) τ R Q) :
    IsPLSphere 1 (Outer ∩ face C) ∧ ∀ x ∈ Outer ∩ face C,
      ∃ s ∈ R.faces, x ∈ simplex s ∧ m₁.boundary false x = x ∧
        diam (envelope (m₁.boundary false) s) < τ/2 ∧
        diam (H.symm '' envelope (m₁.boundary false) s) < τ/2 := by
  refine ⟨p.outer_circle,?_⟩
  intro x hx
  have fix : m₁.boundary false x = x := m₁.exterior_fixed false ⟨hx.2.1,p.outer_frontier.symm.subset hx.1⟩
  obtain ⟨s,hs,hxσ⟩ := R.mem_space_iff.mp (rows.source_space.symm.subset hx.2)
  exact ⟨s,hs,hxσ,fix,(row_envelope_bounds rows).fixed_small s hs x hxσ fix⟩

end RauzyN4.BingFaceRowEnvelope
