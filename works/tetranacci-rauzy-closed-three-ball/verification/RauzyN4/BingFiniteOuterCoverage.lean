import RauzyN4.BingFiniteExteriorReposition

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteOuterCoverage
open BingOriginalSphereRetraction BingActualPairedStage BingCoupledCaptureBudget
open BingFiniteExteriorReposition R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem frontier_near {D : Set E} (hc : IsClosed D) {x y : E}
    (hx : x ∉ D) (hy : y ∈ D) {α : ℝ} (hα : 0 < α) (hnear : dist x y < α) :
    ∃ z ∈ frontier D, dist x z < α := by
  by_contra! hnone
  let W := ball x α
  have sub : W ⊆ Dᶜ ∪ interior D := by
    intro z hz
    by_cases hd : z ∈ D
    · right
      by_contra hI
      exact (not_lt_of_ge (hnone z ⟨subset_closure hd,hI⟩))
        ((dist_comm _ _).trans_lt (mem_ball.mp hz))
    · exact Or.inl hd
  have hW : W ⊆ Dᶜ := (convex_ball x α).isPreconnected.subset_left_of_subset_union hc.isOpen_compl
    isOpen_interior (disjoint_left.mpr (fun z ho hi => ho (interior_subset hi))) sub ⟨x,mem_ball_self hα,hx⟩
  exact hW (mem_ball.mpr ((dist_comm _ _).trans_lt hnear)) hy

/-- The physical mesh is declared before both the seed and its budgets.
For every requested outer layer, a true seed contains the core below that
layer. Calibrate all the mesh centers simultaneously in the actual source
chart while keeping the whole solid and its source closed ball fixed.
The new coordinate estimates hold on open neighborhoods of the named
centers, which offer genuinely unhit members of any fixed topological basis. -/
theorem finite_outer_certificate {𝓑 : Set (Set E)} (h𝓑 : IsTopologicalBasis 𝓑)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (Q : Finset E) (leb : ℝ), 0 < leb ∧ (Q : Set E) ⊆ range e ∧
      (∀ x ∈ range e, ∃ q ∈ Q, ball x leb ⊆ ball q μ) ∧
      ∀ a ∈ euclideanInside, ∀ ε α β : ℝ, 0 < ε → 0 < α → 0 < β →
        ∃ (s t : Stage {a} univ) (J : E ≃ₜ E),
          IsPLHomeomorphOn J univ univ ∧ EqOn J id (closedBall (0:E) 1) ∧
          t.chart = J.symm.trans s.chart ∧ t.carrier = s.carrier ∧
          EqOn t.chart s.chart (closedBall (0:E) 1) ∧
          euclideanTile \ interior t.carrier ⊆ thickening ε (range e) ∧
          frontier t.carrier ⊆ thickening ε (range e) ∧
          ∀ q ∈ Q, ∃ (p : S2) (V O : Set E),
            IsOpen V ∧ q ∈ V ∧ O ∈ 𝓑 ∧ O.Nonempty ∧ O ⊆ V ∩ euclideanInside ∧
            Disjoint V t.carrier ∧
            ∀ y ∈ V, dist y (t.chart p.val) < α ∧ dist (t.chart.symm y) p.val < β := by
  classical
  let S := range e
  have hS : IsCompact S := isCompact_range e.continuous
  have cov : S ⊆ ⋃ q : S, ball q.val μ := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hμ⟩
  obtain ⟨I,hI⟩ := hS.elim_finite_subcover (fun q : S => ball q.val μ) (fun _ => isOpen_ball) cov
  let Q := I.image (Subtype.val : S → E)
  have hsQ : (Q : Set E) ⊆ S := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact z.property
  have hCov : S ⊆ ⋃ q : ↥(Q : Set E), ball q.val μ := by
    intro x hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hi,hxq⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨⟨q.val,Finset.mem_image_of_mem _ hi⟩,hxq⟩
  obtain ⟨leb,hleb,cover⟩ := lebesgue_number_lemma_of_metric hS (fun q : ↥(Q : Set E) => isOpen_ball) hCov
  refine ⟨Q,leb,hleb,hsQ,?_,?_⟩
  · intro x hx
    obtain ⟨q,hq⟩ := cover x hx
    exact ⟨q.val,q.property,hq⟩
  intro a ha ε α β hε hα hβ
  have hcl (q : E) (hq : q ∈ S) : q ∈ closure euclideanInside := by
    rw [closureInside]
    exact euclideanTile_isCompact.isClosed.frontier_subset (boundaryEmbedding_range_eq_frontier.subset hq)
  have proxies (q : ↥(Q : Set E)) : ∃ y ∈ euclideanInside, dist q.val y < α :=
    Metric.mem_closure_iff.mp (hcl q.val (hsQ q.property)) α hα
  choose b hbU hbd using proxies
  let M := euclideanTile \ thickening ε S
  have hM : IsCompact M := euclideanTile_isCompact.diff isOpen_thickening
  have hSU : S ⊆ thickening ε S := fun y hy => mem_thickening_iff.mpr ⟨y,hy,by simpa using hε⟩
  have hMU : M ⊆ euclideanInside := by
    intro y hy
    rw [euclideanInside_eq_interior]
    by_contra hi
    exact hy.2 (hSU (boundaryEmbedding_range_eq_frontier.symm.subset ⟨subset_closure hy.1,hi⟩))
  let C := (M ∪ range b) ∪ {a}
  have hC : IsCompact C := (hM.union (Set.finite_range b).isCompact).union isCompact_singleton
  have hCU : C ⊆ euclideanInside := union_subset (union_subset hMU (range_subset_iff.mpr hbU))
    (singleton_subset_iff.mpr ha)
  obtain ⟨D,hD,hCD,hDU,hFR⟩ := BingOriginalInsideExhaustion.engulf_compact_in_neighborhood C hC
    hCU (thickening ε S) isOpen_thickening hSU
  obtain ⟨G,hG⟩ := chart_of_PL_ball hD
  let s : Stage {a} univ := ⟨D,hD,hDU,(subset_union_right : {a} ⊆ C).trans hCD,subset_univ _,G,hG⟩
  have hqo (q : E) (hq : q ∈ Q) : q ∉ s.carrier := by
    intro hh
    exact actualComplementPair.left_subset_compl (s.inside hh) (boundaryEmbedding_range.subset (hsQ hq))
  have hnear (q : E) (hq : q ∈ Q) : ∃ p : S2, dist q (s.chart p.val) < α := by
    let j : ↥(Q : Set E) := ⟨q,hq⟩
    have hbD : b j ∈ D := interior_subset (hCD (Or.inl (Or.inr (mem_range_self j))))
    obtain ⟨z,hzf,hz⟩ := frontier_near hD.isPolyhedron.isClosed (hqo q hq) hbD hα (hbd j)
    obtain ⟨p,hp,rfl⟩ := hG.symm.subset hzf
    exact ⟨⟨p,hp⟩,hz⟩
  obtain ⟨t,J,hJ,hFix,hchart,hcarrier,hclosed,rect⟩ := calibrate_finite_tasks s Q hqo hβ hnear
  refine ⟨s,t,J,hJ,hFix,hchart,hcarrier,hclosed,?_,?_,?_⟩
  · intro y hy
    by_contra h
    exact hy.2 (hcarrier.symm ▸ hCD (Or.inl (Or.inl (show y ∈ M from ⟨hy.1,h⟩))))
  · exact hcarrier.symm ▸ hFR
  · intro q hq
    obtain ⟨p,V,hV,hqV,hVdis,hVrect⟩ := rect q hq
    obtain ⟨y,hyV,hyU⟩ := _root_.mem_closure_iff.mp (hcl q (hsQ hq)) V hV hqV
    obtain ⟨O,hO,hyO,hsub⟩ := h𝓑.exists_subset_of_mem_open (show y ∈ V ∩ euclideanInside from ⟨hyV,hyU⟩)
      (hV.inter euclideanInside_isOpen)
    exact ⟨p,V,O,hV,hqV,hO,⟨y,hyO⟩,hsub,disjoint_left.mpr (fun z hz hc => hVdis hz (hcarrier.subset hc)),hVrect⟩

end RauzyN4.BingFiniteOuterCoverage

