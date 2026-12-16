import RauzyN4.BingSharedFaceTransport
import RauzyN4.BingSharedFaceCost

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSharedFaceBound

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart CellMotion cellMotion SharedFaceTransport)
open BingSharedFacePhysical (face PhysicalWitness)
open BingSharedFaceCost (pairCost attained_face_cost rim_hausdorff_lower_bounds physical_and_inverse_gap)

set_option autoImplicit false
set_option Elab.async false

/-- Exact chart costs on the common closed face and quantitative separation
of the two full trace circles. The chart advance uses the specified motion. -/
structure FaceBound {C : Bool → Set E} {S T : Set E}
    (H : Chart S) {m : BoundaryMatching C S T} (g : CellMotion m) : Prop where
  attained :
    ∃ z ∈ face C,
      (∀ x ∈ face C, pairCost H.map (m.boundary false) x ≤ pairCost H.map (m.boundary false) z) ∧
      (∀ ε : ℝ, (∀ x ∈ face C, pairCost H.map (m.boundary false) x < ε) ↔
        pairCost H.map (m.boundary false) z < ε) ∧
      hausdorffDist (S ∩ face C) (T ∩ face C) ≤ pairCost H.map (m.boundary false) z ∧
      hausdorffDist (H.map.symm '' (S ∩ face C)) (H.map.symm '' (T ∩ face C)) ≤
        pairCost H.map (m.boundary false) z
  pairing_lower : ∀ (f : E → E) {d : ℝ},
    f '' (S ∩ face C) = T ∩ face C → (∀ x ∈ S ∩ face C, pairCost H.map f x ≤ d) →
      hausdorffDist (S ∩ face C) (T ∩ face C) ≤ d ∧
      hausdorffDist (H.map.symm '' (S ∩ face C)) (H.map.symm '' (T ∩ face C)) ≤ d
  positive_gap :
    ∃ r > (0 : ℝ), ∀ x ∈ S ∩ face C, ∀ y ∈ T ∩ face C,
      r ≤ dist y x ∧ r ≤ dist (H.map.symm x) (H.map.symm y)
  forced_costs :
    let H' := H.advance g
    ∀ (i : Bool) {x y : E}, x ∈ face C → m.boundary i x = y →
      dist (H'.map (H.map.symm x)) (H.map (H.map.symm x)) = dist y x ∧
      dist (H'.map.symm y) (H.map.symm y) = dist (H.map.symm x) (H.map.symm y)
  strict_actual_iff :
    let H' := H.advance g
    ∀ ε : ℝ, (∀ x ∈ face C, pairCost H.map (m.boundary false) x < ε) ↔
      (∀ x ∈ face C, dist (H'.map (H.map.symm x)) (H.map (H.map.symm x)) < ε) ∧
      (∀ y ∈ face C, dist (H'.map.symm y) (H.map.symm y) < ε)

/-- The actual shared-face witness gives the sharp cost test for its given
motion. Every onto pairing of the complete rims pays both trace bounds. -/
theorem face_bound_of_motion {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} (H : Chart S) {m₁ : BoundaryMatching C S T}
    (g : CellMotion m₁) (p : PhysicalWitness C m₀ m₁ Outer) (t : SharedFaceTransport H g) :
    FaceBound H g := by
  have hJ := p.source_circle.isPolyhedron.isCompact
  have hL := p.target_circle.isPolyhedron.isCompact
  refine {
    attained := attained_face_cost H.map (m₁.boundary false)
      p.face_disk.isPolyhedron.isCompact p.face_disk.nonempty
      (t.face_pl false).isPiecewiseAffineOn.continuousOn inter_subset_right (p.rim_image false)
    pairing_lower := ?_
    positive_gap := physical_and_inverse_gap H.map hJ hL p.disjoint_rims
    forced_costs := fun i _ _ hx hy => t.forced_pair_displacements i hx hy
    strict_actual_iff := ?_ }
  · intro f d honto hcost
    obtain ⟨x,hx⟩ := p.source_circle.nonempty
    have nonneg : 0 ≤ d := dist_nonneg.trans ((le_max_left _ _).trans (hcost x hx))
    exact rim_hausdorff_lower_bounds H.map f honto nonneg hcost
  · dsimp only
    intro ε
    constructor
    · intro h
      constructor
      · intro x hx
        exact (t.forced_pair_displacements false hx rfl).1.trans_lt (max_lt_iff.mp (h x hx)).1
      · intro y hy
        obtain ⟨x,hx,hxy⟩ := (t.face_image false).symm.subset hy
        have hc := (max_lt_iff.mp (h x hx)).2
        rw [hxy] at hc
        exact (t.forced_pair_displacements false hx hxy).2.trans_lt hc
    · rintro ⟨hf,hi⟩ x hx
      have hy := (t.face_image false).subset (mem_image_of_mem (m₁.boundary false) hx)
      have e := t.forced_pair_displacements false hx rfl
      exact max_lt_iff.mpr ⟨e.1.symm.trans_lt (hf x hx),e.2.symm.trans_lt (hi _ hy)⟩

theorem face_bound {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} (H : Chart S) (m₁ : BoundaryMatching C S T)
    (p : PhysicalWitness C m₀ m₁ Outer) (t : SharedFaceTransport H (cellMotion m₁)) :
    FaceBound H (cellMotion m₁) :=
  face_bound_of_motion H (cellMotion m₁) p t

/-- A whole-space bound for the selected chart advance must also pay the
Hausdorff costs of the entire two-dimensional cap on each individual cell. -/
theorem cap_budget_lower {C : Bool → Set E} {S T : Set E}
    (H : Chart S) {m : BoundaryMatching C S T} (g : CellMotion m) (i : Bool) {d : ℝ}
    (hf : ∀ x, dist ((H.advance g).map x) (H.map x) ≤ d)
    (hi : ∀ y, dist ((H.advance g).map.symm y) (H.map.symm y) ≤ d) :
    hausdorffDist (S ∩ C i) (T ∩ C i) ≤ d ∧
    hausdorffDist (H.map.symm '' (S ∩ C i)) (H.map.symm '' (T ∩ C i)) ≤ d := by
  apply rim_hausdorff_lower_bounds H.map g.ambient (g.traces i) (dist_nonneg.trans (hf 0))
  intro x _
  have f := hf (H.map.symm x)
  change dist (g.ambient (H.map (H.map.symm x))) (H.map (H.map.symm x)) ≤ d at f
  rw [H.map.apply_symm_apply] at f
  have b := hi (g.ambient x)
  change dist (H.map.symm (g.ambient.symm (g.ambient x))) (H.map.symm (g.ambient x)) ≤ d at b
  rw [g.ambient.symm_apply_apply] at b
  exact max_le_iff.mpr ⟨f,b⟩

end RauzyN4.BingSharedFaceBound
