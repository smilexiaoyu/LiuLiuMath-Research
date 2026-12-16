import RauzyN4.BingPaidAccessFamily

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingAnchoredPairedWindow
open BingOriginalSphereRetraction BingActualPairedStage BingPrescribedOpenHit BingCoupledCaptureBudget
open BingPaidAccessFamily R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Use one fixed sphere coordinate on the whole connected workspace. The
two balls and the component are taken in the incoming chart itself. -/
def window {a : E} (s : Stage {a} univ) (p : S2) (α β : ℝ) : Set E :=
  connectedComponentIn (((euclideanInside \ {a}) ∩ ball (s.chart p.val) (α/8)) ∩
    s.chart.symm ⁻¹' ball p.val (β/8)) (s.chart p.val)

theorem window_geometry {a : E} (s : Stage {a} univ) (p : S2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let W := window s p α β
    IsOpen W ∧ IsPreconnected W ∧ s.chart p.val ∈ W ∧ W ⊆ euclideanInside \ {a} ∧
    W ⊆ coupledTube s α β ∧ diam W < α/2 ∧ diam (s.chart.symm '' W) < β/2 ∧
    (∀ x ∈ W, ∀ y ∈ W, dist x y < α/2) ∧
    ∀ x ∈ W, ∀ y ∈ W, dist (s.chart.symm x) (s.chart.symm y) < β/2 := by
  let T := ((euclideanInside \ {a}) ∩ ball (s.chart p.val) (α/8)) ∩ s.chart.symm ⁻¹' ball p.val (β/8)
  let W := window s p α β
  have hT : IsOpen T := ((euclideanInside_isOpen.sdiff isClosed_singleton).inter isOpen_ball).inter
    (isOpen_ball.preimage s.chart.symm.continuous)
  have hsub : W ⊆ T := connectedComponentIn_subset _ _
  have hf := s.boundary.subset (mem_image_of_mem s.chart p.property)
  have hxc : s.chart p.val ∈ s.carrier := s.pl.isPolyhedron.isClosed.frontier_subset hf
  have hxa : s.chart p.val ∉ ({a} : Set E) := fun hh => hf.2 ((mem_singleton_iff.mp hh).symm ▸ s.core (mem_singleton a))
  have hxT : s.chart p.val ∈ T := ⟨⟨⟨s.inside hxc,hxa⟩,mem_ball_self (by positivity)⟩,by
    change s.chart.symm (s.chart p.val) ∈ ball p.val (β/8)
    rw [s.chart.symm_apply_apply]; exact mem_ball_self (by positivity)⟩
  have fy {y : E} (hy : y ∈ W) : dist y (s.chart p.val) < α/8 := (hsub hy).1.2
  have iy {y : E} (hy : y ∈ W) : dist (s.chart.symm y) p.val < β/8 := (hsub hy).2
  have src : s.chart.symm '' W ⊆ closedBall p.val (β/8) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ball_subset_closedBall (hsub hy).2
  refine ⟨hT.connectedComponentIn,isPreconnected_connectedComponentIn,mem_connectedComponentIn hxT,
    (fun _ h => (hsub h).1.1),?_,?_,?_,?_,?_⟩
  · intro y hy
    have h := hsub hy
    exact ⟨h.1.1.1,p.val,sphere_subset_closedBall p.property,
      (fy hy).le.trans (show α/8 ≤ α by linarith),(iy hy).le.trans (show β/8 ≤ β by linarith)⟩
  · exact (diam_le_of_subset_closedBall (show 0 ≤ α/8 by positivity)
        (fun _ hy => ball_subset_closedBall (hsub hy).1.2)).trans_lt (by linarith)
  · exact (diam_le_of_subset_closedBall (by positivity) src).trans_lt (by linarith)
  · intro x hx y hy
    exact (dist_triangle_right x y (s.chart p.val)).trans_lt (by
      linarith [fy hx,fy hy])
  · intro x hx y hy
    exact (dist_triangle_right _ _ p.val).trans_lt (by
      linarith [iy hx,iy hy])

/-- A preselected list of basis balls may approach through different exterior
components. Meeting the same anchored paired window is sufficient to serve
the entire list on the original incoming stage with one two-sided bill. -/
theorem serve_window {a : E} (s : Stage {a} univ) (p : S2) {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (I : Finset (Set E)) (hit : ∀ O ∈ I, (O ∩ window s p α β).Nonempty) :
    ∃ (t : Stage {a} univ) (_b : ActualPaidBlock Ω (window s p α β) s t α β),
      s.carrier ⊆ t.carrier ∧ ∀ O ∈ I, (O ∩ interior t.carrier).Nonempty := by
  classical
  let W := window s p α β
  obtain ⟨hW,hc,hx,hs,_,_,_,hf,hi⟩ := window_geometry s p hα hβ
  have pick (O : Set E) : ∃ q : E, O ∈ I → q ∈ O ∩ W := by
    by_cases h : O ∈ I
    · obtain ⟨q,hq⟩ := hit O h
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun hi => (h hi).elim⟩
  choose q hq using pick
  have touch : (W ∩ s.carrier).Nonempty := ⟨s.chart p.val,hx,s.pl.isPolyhedron.isClosed.frontier_subset
    (s.boundary.subset (mem_image_of_mem s.chart p.property))⟩
  obtain ⟨t,b,_,inc,served⟩ := paid_batch s hΩ heΩ I (fun _ => W) q (fun _ _ => hW) (fun _ _ => hc)
    (fun _ _ y hy => ⟨⟨(hs hy).1,mem_univ _⟩,(hs hy).2⟩) (fun _ _ => touch)
    (fun i h => (hq i h).2) (fun _ _ _ _ => Or.inl rfl) hα hβ (fun _ _ => hf) (fun _ _ => hi)
  have fix : EqOn b.physical id Wᶜ := b.physicalFix.mono (compl_subset_compl.mpr (iUnion₂_subset (fun _ _ => Subset.rfl)))
  exact ⟨t,{b with physicalFix := fix},inc,fun O h => ⟨q O,(hq O h).1,served O h⟩⟩

end RauzyN4.BingAnchoredPairedWindow
