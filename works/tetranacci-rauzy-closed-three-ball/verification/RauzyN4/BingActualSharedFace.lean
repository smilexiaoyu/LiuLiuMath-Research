import RauzyN4.BingSharedFaceBound
import RauzyN4.BingSharedFaceCandidates

/-! An original inside history first receives the second budget, then an
arbitrarily late first Candidate. Both literal advances carry all rim
points. The coarse two-cell threshold is distinguished from the sharp
cost of the face map itself. -/
noncomputable section
open Set Metric Filter Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingActualSharedFace
open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching FacewiseTrace)
open BingInheritedChart
open BingSharedFaceCandidates BingSharedFacePhysical BingSharedFaceCost BingSharedFaceBound
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000

/-- All labels are points of the very first physical rim, including the
entire continuum on both sides. The charts in this statement are the
outputs of the two Candidates. -/
structure LinkedFace {T : ℕ → Set E} (H₀ : Chart (T 0)) (C : Bool → Set E)
    (c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ)
    (m₀ : BoundaryMatching C (T 0) (T c₀.next.index))
    {l : ℕ} (m₁ : BoundaryMatching C (T c₀.next.index) (T l))
    (c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ) (outer : ℕ) : Prop where
  physical : PhysicalWitness C m₀ m₁ (T outer)
  first_cells : UsesCells c₀ C
  second_cells : UsesCells c₁ C
  second_index : c₁.next.index = l
  first_chart : c₀.next.chart.map = (H₀.advance (rimMotion m₀)).map
  second_chart : c₁.next.chart.map = (c₀.next.chart.advance (rimMotion m₁)).map
  first_face : ∀ x ∈ face C, c₀.next.chart.map (H₀.map.symm x) = m₀.boundary false x
  second_face : ∀ x ∈ face C, c₁.next.chart.map (c₀.next.chart.map.symm x) = m₁.boundary false x
  full_labels : ∀ j, c₀.next.label j = m₀.boundary false j ∧
    c₁.next.label j = m₁.boundary false (c₀.next.label j) ∧
    c₀.next.chart.map.symm (c₀.next.label j) = H₀.map.symm j ∧
    c₁.next.chart.map.symm (c₁.next.label j) = H₀.map.symm j
  middle_range : range c₀.next.label = T c₀.next.index ∩ face C
  next_range : range c₁.next.label = T l ∩ face C
  transport : SharedFaceTransport c₀.next.chart (rimMotion m₁)
  atlas_map : transport.faceAtlas.map none = m₁.boundary false
  atlas_traces : ∀ i, FacewiseTrace transport.faceAtlas (T c₀.next.index) (T l) i
  fixed_membership : Disjoint ((T c₀.next.index ∩ face C) ∪ (T l ∩ face C))
    (T outer ∩ face C)
  face_costs : FaceBound c₀.next.chart (rimMotion m₁)
  retained_cost : cellCost c₀.next.chart.map C = cellCost H₀.map C
  exact_cell_budget : ∀ ε : ℝ,
    (∃ c : Candidate c₀.next ε euclideanInsideᶜ, c.next.index = l ∧ UsesCells c C) ↔
      cellCost c₀.next.chart.map C < ε
  same_motion_under_budget : ∀ ε : ℝ, cellCost c₀.next.chart.map C < ε →
    ∃ c : Candidate c₀.next ε euclideanInsideᶜ, c.next.index = l ∧ UsesCells c C ∧
      c.next.chart.map = c₁.next.chart.map ∧ c.next.label = c₁.next.label

def firstOnFace {T : ℕ → Set E} (H₀ : Chart (T 0)) {C : Bool → Set E} {k : ℕ}
    (m₀ : BoundaryMatching C (T 0) (T k)) (hk : 0 < k) (hin : ∀ i, C i ⊆ euclideanInside) :
    Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ :=
  rimCandidate (rimRoot T H₀ C) m₀ hk hin (fun j => j.property.2) (fits_firstBudget H₀.map hin)

/-- Build both Candidates from the one physical witness while keeping its
chosen maps on the complete shared face. -/
theorem link_on_face {T : ℕ → Set E} (H₀ : Chart (T 0)) {C : Bool → Set E} {k l outer : ℕ}
    (m₀ : BoundaryMatching C (T 0) (T k)) (m₁ : BoundaryMatching C (T k) (T l))
    (hk : 0 < k) (hkl : k < l) (hS : IsPLSphere 2 (T k))
    (p : PhysicalWitness C m₀ m₁ (T outer)) :
    let c₀ := firstOnFace H₀ m₀ hk p.cell_inside
    ∃ c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ,
      LinkedFace H₀ C c₀ m₀ m₁ c₁ outer := by
  classical
  let u := rimRoot T H₀ C
  have start : ∀ j, u.label j ∈ face C := fun j => j.property.2
  have fit := fits_firstBudget H₀.map p.cell_inside
  let c₀ := firstOnFace H₀ m₀ hk p.cell_inside
  have lab₀ (j) : c₀.next.label j = m₀.boundary false j := by
    change m₀.boundary (finTwoEquiv (finTwoEquiv.symm false)) j.val = _
    rw [Equiv.apply_symm_apply]
  have J : range c₀.next.label = T k ∩ face C := by
    rw [show c₀.next.label = fun j : ↥(T 0 ∩ face C) => m₀.boundary false j.val from funext lab₀,
      Set.range_comp',Subtype.range_coe]
    exact p.initial_rim_image false
  have labels (j) : c₀.next.label j ∈ face C := (J.subset (mem_range_self j)).2
  have cost := rimCandidate_cost_retained (u := u) (k := k) m₀ hk p.cell_inside start fit
  have fit₁ : cellCost c₀.next.chart.map C < firstBudget H₀.map := cost.trans_lt fit
  have hnext : c₀.next.index < l := hkl
  let c₁ := rimCandidate c₀.next m₁ hnext p.cell_inside labels fit₁
  have lab₁ (j) : c₁.next.label j = m₁.boundary false (c₀.next.label j) :=
    rimCandidate_label m₁ hnext p.cell_inside labels fit₁ j
  have L : range c₁.next.label = T l ∩ face C := by
    rw [show c₁.next.label = fun j => m₁.boundary false (c₀.next.label j) from funext lab₁,
      Set.range_comp',J]
    exact p.rim_image false
  have tr := shared_face_transport_of_motion c₀.next.chart (rimMotion m₁)
    p.face_disk hS p.interior_source p.interior_target
  have firstFace (x) (hx : x ∈ face C) : c₀.next.chart.map (H₀.map.symm x) = m₀.boundary false x := by
    change (rimMotion m₀).ambient (H₀.map (H₀.map.symm x)) = _
    rw [H₀.map.apply_symm_apply]
    exact (rimMotion m₀).skeleton false (BingClosedCellSuccessor.shared_subset_frontier m₀ (by decide : false ≠ true) hx)
  have hd := firstBudget_pos H₀.map
  have houter : T outer = frontier (C false ∪ C true) := by
    rw [← two_cell_union]
    exact p.outer_frontier.symm
  refine ⟨c₁,{
    physical := p
    first_cells := ⟨finTwoEquiv,fun _ => rfl⟩
    second_cells := ⟨finTwoEquiv,fun _ => rfl⟩
    second_index := rfl
    first_chart := rfl
    second_chart := rfl
    first_face := firstFace
    second_face := fun _ hx => tr.forward false hx
    full_labels := fun j => ⟨lab₀ j,lab₁ j,(c₀.next_spec hd).2.2.2.1 j,
      ((c₁.next_spec hd).2.2.2.1 j).trans ((c₀.next_spec hd).2.2.2.1 j)⟩
    middle_range := J
    next_range := L
    transport := tr
    atlas_map := rfl
    atlas_traces := tr.facewiseTrace
    fixed_membership := ?_
    face_costs := face_bound_of_motion c₀.next.chart (rimMotion m₁) p tr
    retained_cost := cost
    exact_cell_budget := fun _ => prescribed_budget_iff m₁ hnext p.cell_inside labels
    same_motion_under_budget := fun _ fit₂ =>
      ⟨rimCandidate c₀.next m₁ hnext p.cell_inside labels fit₂,rfl,⟨finTwoEquiv,fun _ => rfl⟩,rfl,rfl⟩ }⟩
  apply Set.disjoint_left.mpr
  intro x hx ho
  have front := houter.subset ho.1
  rcases hx with hs | ht
  · exact front.2 (p.interior_source hs.1)
  · exact front.2 (p.interior_target ht.1)

theorem actual_pair_at {a : E} (ha : a ∈ euclideanInside) {W : C(unitInterval × S2,E)}
    {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))) (k : ℕ) (hk : 0 < k) :
    let H₀ : Chart (terminal s 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
    ∃ (C : Bool → Set E) (c₀ : Candidate (rimRoot (terminal s) H₀ C) (firstBudget H₀.map) euclideanInsideᶜ)
      (m₀ : BoundaryMatching C (terminal s 0) (terminal s c₀.next.index))
      (m₁ : BoundaryMatching C (terminal s c₀.next.index) (terminal s (c₀.next.index+1)))
      (c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ),
      c₀.next.index = k ∧ LinkedFace H₀ C c₀ m₀ m₁ c₁ (c₀.next.index+2) := by
  let H₀ : Chart (terminal s 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
  obtain ⟨C,m₀,m₁,p⟩ := actual_shared_face ha s 0 k (k+1) hk (Nat.lt_succ_self k)
  obtain ⟨c₁,link⟩ := link_on_face H₀ m₀ m₁ hk (Nat.lt_succ_self k)
    (s k).selected.chosen.stage.isPLSphere p
  exact ⟨C,firstOnFace H₀ m₀ hk p.cell_inside,m₀,m₁,c₁,rfl,link⟩

/-- The original inside history, the coarse first budget and the input sphere
chart are fixed before the requested second tolerance. A genuine first
candidate is produced after that tolerance and after an arbitrary cutoff. -/
theorem original_preselected_shared_face (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (a : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame a)
      (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))),
      a ∈ euclideanInside ∧ (∀ q, W (1,q) = boundaryEmbedding q) ∧
      let H₀ : Chart (terminal s 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      0 < firstBudget H₀.map ∧ ∀ ε₁ > (0 : ℝ), ∀ cutoff : ℕ,
      ∃ (C : Bool → Set E) (c₀ : Candidate (rimRoot (terminal s) H₀ C) (firstBudget H₀.map) euclideanInsideᶜ)
        (m₀ : BoundaryMatching C (terminal s 0) (terminal s c₀.next.index))
        (m₁ : BoundaryMatching C (terminal s c₀.next.index) (terminal s (c₀.next.index+1)))
        (c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ),
        cutoff < c₀.next.index ∧ (∀ n ≥ c₀.next.index, b n < min (ε₁/8) markGap) ∧
        (∀ n ≥ c₀.next.index, ∀ p ∈ fixedWordBoundary, ∃ y ∈ terminal s n, dist y p < ε₁/8) ∧
        LinkedFace H₀ C c₀ m₀ m₁ c₁ (c₀.next.index+2) ∧
        3 * markGap < max (diam (C false)) (diam (C true)) ∧
        (ε₁ ≤ 3 * markGap → ¬ ∃ c : Candidate c₀.next ε₁ euclideanInsideᶜ,
          c.next.index = c₀.next.index+1 ∧ UsesCells c C) := by
  classical
  obtain ⟨a,W,F,s,ha,hend,_⟩ := BingPrepaidRayHistory.exists_inside_prepaid_ray_history b hb
  let H₀ : Chart (terminal s 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
  refine ⟨a,W,F,s,ha,hend,firstBudget_pos H₀.map,?_⟩
  intro ε₁ hε cutoff
  have hδ : 0 < min (ε₁/8) markGap := lt_min (by positivity) markGap_pos
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hs.tendsto_atTop_zero.eventually_lt_const hδ)
  let k := max (cutoff+1) M
  have after : cutoff < k := (Nat.lt_succ_self cutoff).trans_le (le_max_left _ _)
  have rate {n : ℕ} (hn : k ≤ n) : b n < min (ε₁/8) markGap := hM n ((le_max_right _ _).trans hn)
  obtain ⟨C,c₀,m₀,m₁,c₁,hidx,P⟩ := actual_pair_at ha s k ((Nat.zero_le _).trans_lt after)
  have middle : b c₀.next.index < markGap := (rate hidx.ge).trans_le (min_le_right _ _)
  have big := two_cell_mesh_floor s c₀.next.index middle C (fun i => (m₁.ball i).isPolyhedron.isCompact)
    (P.physical.interior_source.trans interior_subset) P.physical.face_disk.nonempty
  refine ⟨C,c₀,m₀,m₁,c₁,after.trans_eq hidx.symm,fun n hn => rate (hidx.ge.trans hn),?_,P,big,?_⟩
  · intro n hn p hp
    obtain ⟨x,hx,hnear⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s n
      (F (n+1)).chart (s n).sphere_image p hp
    exact ⟨_,(s n).sphere_image.subset (mem_image_of_mem _ hx),
      hnear.trans ((rate (hidx.ge.trans hn)).trans_le (min_le_left _ _))⟩
  · intro small witness
    have pay := (P.exact_cell_budget ε₁).1 witness
    exact (not_lt_of_ge (big.le.trans (le_max_left _ _))) (pay.trans_le small)

end RauzyN4.BingActualSharedFace
