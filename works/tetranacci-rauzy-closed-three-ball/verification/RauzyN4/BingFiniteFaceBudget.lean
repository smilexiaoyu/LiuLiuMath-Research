import RauzyN4.BingMovingFaceMesh
import RauzyN4.BingActualSharedFace

/-! Finite tests on the shared face for the two actual chart maps. -/
noncomputable section
open Set Metric Topology
namespace RauzyN4.BingFiniteFaceBudget
open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart Candidate)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingSharedFacePhysical (face)
open BingSharedFaceCost (pairCost)
open BingActualSharedFace (LinkedFace)
open BingMovingFaceMesh (MovingFaces inverseCost)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

def StrictAdvance (H G : E ≃ₜ E) (W : Set E) (ε : ℝ) : Prop :=
  (∀ x ∈ W, dist (G (H.symm x)) x < ε) ∧ (∀ y ∈ W, dist (G.symm y) (H.symm y) < ε)

/-- Both peaks are evaluated at vertices of the same fine domain mesh. The
first value is exact; the second is a lower bound with a certified gap. -/
structure VertexPeaks (H : E ≃ₜ E) (W : Set E) (φ : E → E) (τ : ℝ)
    (R : BingMovingFaceMesh.Complex) (u v : E) : Prop where
  phys_vertex : u ∈ R.vertices
  inv_vertex : v ∈ R.vertices
  phys_on_face : u ∈ W
  inv_on_face : v ∈ W
  phys_max : ∀ x ∈ W, dist (φ x) x ≤ dist (φ u) u
  inv_vertex_max : ∀ w ∈ R.vertices, inverseCost H φ w ≤ inverseCost H φ v
  inv_upper : ∀ x ∈ W, inverseCost H φ x < inverseCost H φ v + τ/2

theorem same_mesh_vertex_peaks {H : E ≃ₜ E} {W J L : Set E} {φ : E → E}
    {τ : ℝ} {R Q : BingMovingFaceMesh.Complex} (rows : MovingFaces H W J L φ τ R Q)
    (hne : W.Nonempty) (hW : IsCompact W) (hφ : MapsTo φ W W) :
    ∃ u v, VertexPeaks H W φ τ R u v := by
  obtain ⟨u,hu,huW,peak⟩ := rows.physical_peak
  obtain ⟨v,hv,hvW,vertex,upper⟩ := BingMovingFaceMesh.inverse_sampling rows hne hW hφ
  exact ⟨u,v,hu,hv,huW,hvW,peak,vertex,upper⟩

section Actual
variable {T : ℕ → Set E} {H₀ : Chart (T 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (T 0) (T c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (T c₀.next.index) (T l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}

theorem actual_chart_cost_iff (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) (ε : ℝ) :
    StrictAdvance c₀.next.chart.map c₁.next.chart.map (face C) ε ↔
      ∀ x ∈ face C, pairCost c₀.next.chart.map (m₁.boundary false) x < ε := by
  unfold StrictAdvance
  rw [link.second_chart]
  simpa only [Homeomorph.apply_symm_apply] using (link.face_costs.strict_actual_iff ε).symm

/-- These are the two costs incurred by this precise pair of charts at a
label x and its actual image. In particular the inverse test uses the
middle chart, with no affine assumption on its inverse. -/
theorem actual_cost_at_label (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) {x : E} (hx : x ∈ face C) :
    let H := c₀.next.chart.map
    let G := c₁.next.chart.map
    let φ := m₁.boundary false
    dist (G (H.symm x)) x = dist (φ x) x ∧
    dist (G.symm (φ x)) (H.symm (φ x)) = inverseCost H φ x := by
  dsimp only
  rw [link.second_chart]
  simpa only [Homeomorph.apply_symm_apply, inverseCost] using
    link.face_costs.forced_costs false hx (rfl : m₁.boundary false x = _)

/-- The peak on the whole face is enclosed by two finite quantities.
Both the physical maximum and the inverse vertex maximum have actual
witnesses on the current mesh. -/
theorem actual_peak_interval (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) {τ : ℝ}
    {R : BingMovingFaceMesh.Complex} {u v : E} (hτ : 0 < τ)
    (peaks : VertexPeaks c₀.next.chart.map (face C) (m₁.boundary false) τ R u v) :
    let H := c₀.next.chart.map
    let φ := m₁.boundary false
    ∃ z ∈ face C, (∀ x ∈ face C, pairCost H φ x ≤ pairCost H φ z) ∧
      max (dist (φ u) u) (inverseCost H φ v) ≤ pairCost H φ z ∧
      pairCost H φ z < max (dist (φ u) u) (inverseCost H φ v) + τ/2 ∧
      ∀ ε : ℝ, StrictAdvance H c₁.next.chart.map (face C) ε ↔ pairCost H φ z < ε := by
  dsimp only
  obtain ⟨z,hz,upper,exactTest,_,_⟩ := link.face_costs.attained
  refine ⟨z,hz,upper,max_le ((le_max_left _ _).trans (upper u peaks.phys_on_face))
    ((le_max_right _ _).trans (upper v peaks.inv_on_face)),?_,
    fun ε => (actual_chart_cost_iff link ε).trans (exactTest ε)⟩
  apply max_lt_iff.mpr
  constructor
  · exact ((peaks.phys_max z hz).trans (le_max_left _ _)).trans_lt
      (lt_add_of_pos_right _ (by positivity))
  · exact (peaks.inv_upper z hz).trans_le (add_le_add (le_max_right _ _) le_rfl)

/-- A stage passes a strict budget on the actual whole face exactly when
one finite actual triangulation certifies it. No computable representation
of the input homeomorphisms or a rate uniform over different stages is assumed. -/
theorem actual_budget_iff_finite (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) (ε : ℝ) :
    let H := c₀.next.chart.map
    let φ := m₁.boundary false
    StrictAdvance H c₁.next.chart.map (face C) ε ↔
      ∃ (τ : ℝ) (_ : 0 < τ) (R Q : BingMovingFaceMesh.Complex),
        MovingFaces H (face C) (T c₀.next.index ∩ face C) (T l ∩ face C) φ τ R Q ∧
        ∀ w ∈ R.vertices, dist (φ w) w < ε ∧ inverseCost H φ w + τ/2 ≤ ε := by
  dsimp only
  let H := c₀.next.chart.map
  let φ := m₁.boundary false
  let p := link.physical
  constructor
  · intro h
    obtain ⟨z,hz,bound,exactTest,_,_⟩ := link.face_costs.attained
    let τ := ε - pairCost H φ z
    have gap := (exactTest ε).mp ((actual_chart_cost_iff link ε).mp h)
    have ht : 0 < τ := sub_pos.mpr gap
    obtain ⟨R,Q,rows⟩ := BingMovingFaceMesh.produce_moving_faces c₀.next.chart p ht
    refine ⟨τ,ht,R,Q,rows,?_⟩
    intro w hw
    have here := rows.source_space.subset (R.vertices_subset_space hw)
    have phys : dist (φ w) w ≤ pairCost H φ z := (le_max_left _ _).trans (bound w here)
    have inv : inverseCost H φ w ≤ pairCost H φ z := (le_max_right _ _).trans (bound w here)
    refine ⟨phys.trans_lt gap,?_⟩
    dsimp only [τ]
    linarith
  · rintro ⟨τ,_,R,Q,rows,test⟩
    obtain ⟨u,v,peaks⟩ := same_mesh_vertex_peaks rows p.face_disk.nonempty
      p.face_disk.isPolyhedron.isCompact p.face_pl.bijOn.mapsTo
    apply (actual_chart_cost_iff link ε).mpr
    intro x hx
    exact max_lt_iff.mpr ⟨(peaks.phys_max x hx).trans_lt (test u peaks.phys_vertex).1,
      (peaks.inv_upper x hx).trans_le (test v peaks.inv_vertex).2⟩

end Actual
end RauzyN4.BingFiniteFaceBudget
