import RauzyN4.BingActualSharedFace
import RauzyN4.BingActualCandidateCardinality
import RauzyN4.BingSharedFaceSelection
import RauzyN4.BingSharedFaceGraph

/-! The physical circle and both actual caps are tested together on one
pair of cells. The inverse test uses the same first Candidate chosen for
this pair. -/
noncomputable section
open Set Metric Filter Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingPrepaidSharedRims
open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart BingSharedFaceCandidates BingSharedFacePhysical BingSharedFaceCost
open BingActualSharedFace BingSharedFaceSelection BingSharedFaceGraph
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

/-- After a tolerance and cutoff are specified, select one pair of
physical cells and two late levels. The entire pair of labelled disk
sections and their common rim recur within the physical tolerance. -/
theorem original_prepaid_cap_and_rim_pair (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (a : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame a)
      (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))),
      a ∈ euclideanInside ∧ (∀ q, W (1,q) = boundaryEmbedding q) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      0 < firstBudget H₀.map ∧ ∀ ε₁ > (0 : ℝ), ∀ cutoff : ℕ,
      ∃ (N l : ℕ) (C : Bool → Set E)
        (c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ)
        (m₀ : BoundaryMatching C (T 0) (T c₀.next.index))
        (m₁ : BoundaryMatching C (T c₀.next.index) (T l))
        (c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ),
        cutoff < c₀.next.index ∧ c₀.next.index < l ∧ l ≤ N ∧
        (∀ n ≥ c₀.next.index, b n < min (ε₁/8) markGap) ∧
        (∀ p ∈ fixedWordBoundary,
          (∃ x ∈ A, dist (c₀.next.chart.map x) p < ε₁/8) ∧
          (∃ y ∈ A, dist (c₁.next.chart.map y) p < ε₁/8)) ∧
        LinkedFace H₀ C c₀ m₀ m₁ c₁ (N+1) ∧
        TwoSidedNear (ε₁/2) (T c₀.next.index ∩ face C) (T l ∩ face C) ∧
        hausdorffDist (T c₀.next.index ∩ face C) (T l ∩ face C) < ε₁/2 ∧
        (∀ i, TwoSidedNear (ε₁/2) (T c₀.next.index ∩ C i) (T l ∩ C i) ∧
          hausdorffDist (T c₀.next.index ∩ C i) (T l ∩ C i) < ε₁/2) ∧
        GraphTest c₀.next.chart (T c₀.next.index ∩ face C) (T l ∩ face C) ∧
        3 * markGap < max (diam (C false)) (diam (C true)) ∧
        (∀ (δ : ℝ) (B : Set E) (c : Candidate c₀.next δ B), 0 < δ →
          6 * markGap < (c.count : ℝ) * δ) ∧
        (ε₁ ≤ 3 * markGap → ∀ (B : Set E) (c : Candidate c₀.next ε₁ B), 2 < c.count) := by
  classical
  obtain ⟨a,W,F,s,ha,hend,_⟩ := BingPrepaidRayHistory.exists_inside_prepaid_ray_history b hb
  let T := terminal s
  let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
  refine ⟨a,W,F,s,ha,hend,firstBudget_pos H₀.map,?_⟩
  intro ε₁ hε cutoff
  have hδ : 0 < min (ε₁/8) markGap := lt_min (by positivity) markGap_pos
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hs.tendsto_atTop_zero.eventually_lt_const hδ)
  obtain ⟨N,k,l,C,m₀,m₁,late,hkl,hN,p,rim,haus,caps⟩ :=
    actual_late_close_face_and_caps ha s (max cutoff M) ε₁ hε
  have hk : 0 < k := (Nat.zero_le _).trans_lt late
  have rate {n : ℕ} (hn : k ≤ n) : b n < min (ε₁/8) markGap :=
    hM n ((le_max_right cutoff M).trans (late.le.trans hn))
  let c₀ := firstOnFace H₀ m₀ hk p.cell_inside
  obtain ⟨c₁,link⟩ := link_on_face H₀ m₀ m₁ hk hkl (s k).selected.chosen.stage.isPLSphere p
  have hits (n) (hn : k ≤ n) (g : E ≃ₜ E) (h : g '' A = T n) (x : E) (hx : x ∈ fixedWordBoundary) :
      ∃ y ∈ A, dist (g y) x < ε₁/8 := by
    obtain ⟨y,hy,hd⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s n g h x hx
    exact ⟨y,hy,hd.trans ((rate hn).trans_le (min_le_left _ _))⟩
  have image₁ : c₁.next.chart.map '' A = T l :=
    c₁.next.chart.image.trans (congrArg T link.second_index)
  have big := two_cell_mesh_floor s k ((rate le_rfl).trans_le (min_le_right _ _)) C
    (fun i => (m₁.ball i).isPolyhedron.isCompact) (p.interior_source.trans interior_subset) p.face_disk.nonempty
  have lateRate : b c₀.next.index < markGap := (rate le_rfl).trans_le (min_le_right _ _)
  refine ⟨N,l,C,c₀,m₀,m₁,c₁,(le_max_left _ _).trans_lt late,hkl,hN,fun _ hn => rate hn,
    fun x hx => ⟨hits k le_rfl c₀.next.chart.map c₀.next.chart.image x hx,
      hits l hkl.le c₁.next.chart.map image₁ x hx⟩,link,rim,haus,caps,?_,big,?_,?_⟩
  · exact graph_test c₀.next.chart p
  · intro δ B c hδ
    have size := BingActualCandidateCardinality.actual_candidate_cardinality ha s hδ c
    dsimp only [markGap] at lateRate ⊢
    linarith
  · intro small B c
    exact BingActualCandidateCardinality.small_candidate_needs_more_than_two ha s lateRate hε small c

end RauzyN4.BingPrepaidSharedRims
