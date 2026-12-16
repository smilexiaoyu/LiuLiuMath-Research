import RauzyN4.BingPrepaidSharedRims
import RauzyN4.BingFiniteFaceBudget
import RauzyN4.BingFaceRowEnvelope
import RauzyN4.BingMovingFaceEdges
import RauzyN4.BingFixedPatchObstruction
import RauzyN4.BingInitialFaceModulus
import RauzyN4.BingInvariantTerminalPatches
import RauzyN4.BingActualRimPatchFamily

/-! Finite measurements and closed patches for the actual prepaid pair
on one fixed-word history. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingActualFacePatchProgress
open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart Candidate terminal)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingSharedFacePhysical (face)
open BingSharedFaceCost (markGap markGap_pos)
open BingActualSharedFace (LinkedFace)
open BingMovingFaceMesh (MovingFaces inverseCost simplex)
open BingMovingFaceEdges (MovingRimEdges)
open BingFiniteFaceBudget (VertexPeaks StrictAdvance)
open BingFaceRowEnvelope (RowEnvelopeBounds envelope)
open BingFixedPatchObstruction (FixedFrame advanceMap)
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- On each actual mesh, both complete rim circles, the finite costs,
and the outer fixed points refer to the very same rows. -/
structure FacePatchData (H : E ≃ₜ E) (W J L Perimeter : Set E) (φ : E → E)
    (τ : ℝ) (R Q : BingMovingFaceMesh.Complex) : Prop where
  rows : MovingFaces H W J L φ τ R Q
  edges : MovingRimEdges J L φ R Q
  bounds : RowEnvelopeBounds H φ τ R
  peaks : ∃ u v, VertexPeaks H W φ τ R u v
  rim_disjoint : Disjoint J L
  perimeter : IsPLSphere 1 Perimeter ∧ ∀ x ∈ Perimeter,
    ∃ s ∈ R.faces, x ∈ simplex s ∧ φ x = x ∧
      diam (envelope φ s) < τ/2 ∧ diam (H.symm '' envelope φ s) < τ/2
  invariant_rim_pieces_impossible : ∀ g : E → E, g '' J = L →
    ¬ ∀ s ∈ (DifferentialGeometry.Topology.PiecewiseLinear.restrict R J).faces,
      MapsTo g (simplex s) (simplex s)

theorem linked_face_patch_data {T : ℕ → Set E} {H₀ : Chart (T 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (T 0) (T c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (T c₀.next.index) (T l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}
    (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) {τ : ℝ} (hτ : 0 < τ) :
    ∃ R Q, FacePatchData c₀.next.chart.map (face C) (T c₀.next.index ∩ face C)
      (T l ∩ face C) (T outer ∩ face C) (m₁.boundary false) τ R Q := by
  let p := link.physical
  obtain ⟨R,Q,rows⟩ := BingMovingFaceMesh.produce_moving_faces c₀.next.chart p hτ
  exact ⟨R,Q,rows,BingMovingFaceEdges.actual_moving_rim_edges p rows,
    BingFaceRowEnvelope.row_envelope_bounds rows,BingFiniteFaceBudget.same_mesh_vertex_peaks rows
      p.face_disk.nonempty p.face_disk.isPolyhedron.isCompact p.face_pl.bijOn.mapsTo,
    p.disjoint_rims,BingFaceRowEnvelope.actual_perimeter_small_rows p rows,fun _ him =>
      BingMovingFaceMesh.aligned_invariant_rows_impossible rows p.source_circle.nonempty p.disjoint_rims him⟩

/-- The actual mark distance gives an integer lower bound for the
number of three-dimensional cells in any candidate at this stage. -/
theorem candidate_count_floor {a : E} (ha : a ∈ euclideanInside) {W : C(unitInterval × S2,E)}
    {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))) {κ : Type*}
    {u : BingInheritedChart.Node (terminal s) κ} {δ : ℝ} (hd : 0 < δ) {B : Set E}
    (small : b u.index < markGap) (c : Candidate u δ B) :
    ⌊(dist (mark 0 : E) (mark 1 : E) - 2 * b u.index) / δ⌋₊ + 1 ≤ c.count := by
  have pay := BingActualCandidateCardinality.actual_candidate_cardinality ha s hd c
  have pos : 0 < dist (mark 0 : E) (mark 1 : E) := by
    have h : 0 < dist (mark 0 : E) (mark 1 : E) / 8 := markGap_pos
    linarith
  have nonneg : 0 ≤ dist (mark 0 : E) (mark 1 : E) - 2 * b u.index := by
    change b u.index < dist (mark 0 : E) (mark 1 : E) / 8 at small
    linarith
  exact (Nat.floor_lt (div_nonneg nonneg hd.le)).2 ((div_lt_iff₀ hd).2 pay)

/-- Even allowing permutations and moving interfaces, the actual old
rim cannot be a subunion of a finite family closed under taking actual
images. In particular the two complexes constructed for this map must
be different. -/
theorem linked_mesh_must_change {a : E} (ha : a ∈ euclideanInside) {W : C(unitInterval × S2,E)}
    {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {H₀ : Chart (terminal s 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot (terminal s) H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (terminal s 0) (terminal s c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (terminal s c₀.next.index) (terminal s l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}
    (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    {τ : ℝ} {R Q : BingMovingFaceMesh.Complex}
    (rows : MovingFaces c₀.next.chart.map (face C) (terminal s c₀.next.index ∩ face C)
      (terminal s l ∩ face C) (m₁.boundary false) τ R Q) :
    (¬ ∀ d ∈ R.faces, ∃ t ∈ R.faces, m₁.boundary false '' simplex d = simplex t) ∧ R ≠ Q := by
  classical
  have he := link.second_index
  subst l
  let J := terminal s c₀.next.index ∩ face C
  let A := DifferentialGeometry.Topology.PiecewiseLinear.restrict R J
  have cover : ⋃₀ (simplex '' A.faces) = J := by
    refine Eq.trans ?_ (show A.space = J from rows.source_rim)
    ext x
    simp only [mem_sUnion,mem_image,A.mem_space_iff]
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,hx⟩
      exact ⟨t,ht,hx⟩
    · rintro ⟨t,ht,hx⟩
      exact ⟨simplex t,⟨t,ht,rfl⟩,hx⟩
  have changing : ¬ ∀ d ∈ R.faces, ∃ t ∈ R.faces, m₁.boundary false '' simplex d = simplex t := by
    intro stable
    apply BingInvariantTerminalPatches.actual_rim_finite_patches_impossible ha s c₁.later
      c₀.next.chart c₁.next.chart link.physical (fun x hx => link.second_face x hx)
      (rows.finite_source.image simplex)
      (image_mono (DifferentialGeometry.Topology.PiecewiseLinear.restrict_faces_subset R J)) cover
    · rintro _ ⟨d,hd,rfl⟩
      exact (R.convexHull_subset_space hd).trans rows.source_space.subset
    · rintro _ ⟨d,hd,rfl⟩
      obtain ⟨t,ht,eq⟩ := stable d hd
      exact ⟨t,ht,eq.symm⟩
  refine ⟨changing,?_⟩
  rintro rfl
  apply changing
  intro d hd
  obtain ⟨t,ht,_,him⟩ := rows.image_row d hd
  exact ⟨t,ht,him⟩

/-- Choose the original history first. A prepaid tolerance and an arbitrary
cutoff then select one pair of actual advances. The evaluation accuracy
can be refined arbitrarily on that same pair and same inherited chart. -/
theorem original_prepaid_face_patches (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (a : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame a)
      (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))),
      a ∈ euclideanInside ∧ (∀ q, W (1,q) = boundaryEmbedding q) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      0 < firstBudget H₀.map ∧ ∀ ε₁ > (0 : ℝ), ∀ cutoff : ℕ,
      let η := BingInitialFaceModulus.inverseRadius H₀.map ε₁
      0 < η ∧
      ∃ (N l : ℕ) (C : Bool → Set E)
        (c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ)
        (m₀ : BoundaryMatching C (T 0) (T c₀.next.index))
        (m₁ : BoundaryMatching C (T c₀.next.index) (T l))
        (c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ),
        cutoff < c₀.next.index ∧ c₀.next.index < l ∧ l ≤ N ∧
        (∀ n ≥ c₀.next.index, b n < min (ε₁/8) markGap) ∧
        (∀ p ∈ fixedWordBoundary, (∃ x ∈ A, dist (c₀.next.chart.map x) p < ε₁/8) ∧
          (∃ y ∈ A, dist (c₁.next.chart.map y) p < ε₁/8)) ∧
        LinkedFace H₀ C c₀ m₀ m₁ c₁ (N+1) ∧
        BingInitialFaceModulus.InitialVertexTest H₀.map c₀.next.chart.map c₁.next.chart.map (face C) ∧
        (∃ δ > (0 : ℝ), ∀ τ > (0 : ℝ), ∃ R Q, R ≠ Q ∧
          FacePatchData c₀.next.chart.map (face C) (T c₀.next.index ∩ face C) (T l ∩ face C)
            (T (N+1) ∩ face C) (m₁.boundary false) τ R Q ∧
          BingActualRimPatchFamily.LocalFamily c₀.next.chart.map (face C) (T (N+1) ∩ face C)
            (T c₀.next.index ∩ face C) (T l ∩ face C) (m₁.boundary false) ε₁ δ τ R) ∧
        (∀ δ > (0 : ℝ), ∀ (B : Set E) (c : Candidate c₀.next δ B),
          ⌊(dist (mark 0 : E) (mark 1 : E) - 2 * b c₀.next.index) / δ⌋₊ + 1 ≤ c.count) ∧
        (∀ n : ℕ, ¬ ∃ P : Fin n → Set E,
          FixedFrame univ P (advanceMap c₀.next.chart.map c₁.next.chart.map) ∧
          ∀ i, diam (c₀.next.chart.map.symm '' P i) < 2) := by
  obtain ⟨a,W,F,s,ha,hend,first,pick⟩ := BingPrepaidSharedRims.original_prepaid_cap_and_rim_pair b hb hs
  refine ⟨a,W,F,s,ha,hend,first,?_⟩
  intro ε hε cutoff
  refine ⟨(BingInitialFaceModulus.inverseRadius_spec _ hε).1,?_⟩
  obtain ⟨N,l,C,c₀,m₀,m₁,c₁,late,kl,lN,rate,hits,link,_⟩ := pick ε hε cutoff
  refine ⟨N,l,C,c₀,m₀,m₁,c₁,late,kl,lN,rate,hits,link,BingInitialFaceModulus.linked_initial_vertex_test link,?_,
    fun _ hd _ c => candidate_count_floor ha s hd ((rate _ le_rfl).trans_le (min_le_right _ _)) c,
    fun _ => BingFixedPatchObstruction.actual_terminal_excludes_subtwo_frames ha s link⟩
  obtain ⟨δ,hd,family⟩ := BingActualRimPatchFamily.actual_rim_patch_family link.physical c₀.next.chart.map hε
  refine ⟨δ,hd,?_⟩
  intro τ ht
  obtain ⟨R,Q,data⟩ := linked_face_patch_data link ht
  exact ⟨R,Q,(linked_mesh_must_change ha s link data.rows).2,data,family data.rows⟩

end RauzyN4.BingActualFacePatchProgress
