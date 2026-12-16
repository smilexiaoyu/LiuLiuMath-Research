import RauzyN4.BingPairedFrontierRooms

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPaidOuterSamples
open BingOriginalSphereRetraction BingActualPairedStage BingPrescribedOpenHit BingDisjointAttachedBatch
open BingPairedFrontierRooms BingFiniteOuterCoverage R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem unhit_basis_near {D W : Set E} (hc : IsClosed D) (hW : IsOpen W) {x : E}
    (hx : x ∈ frontier D) (hxW : x ∈ W) {𝓑 : Set (Set E)} (hb : IsTopologicalBasis 𝓑) :
    ∃ O ∈ 𝓑, O.Nonempty ∧ closure O ⊆ W \ D := by
  have he : x ∈ closure Dᶜ := by rw [closure_compl]; exact hx.2
  obtain ⟨y,hyW,hyD⟩ := _root_.mem_closure_iff.mp he W hW hxW
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((hW.sdiff hc).mem_nhds ⟨hyW,hyD⟩)
  obtain ⟨O,hO,hyO,ho⟩ := hb.exists_subset_of_mem_open (mem_ball_self (x := y) (half_pos hr)) isOpen_ball
  have hcO : closure O ⊆ closedBall y (r/2) := closure_minimal (ho.trans ball_subset_closedBall) isClosed_closedBall
  exact ⟨O,hO,⟨y,hyO⟩,hcO.trans ((closedBall_subset_ball (half_lt_self hr)).trans sub)⟩

/-- The incoming stage can be any stage meeting the displayed finite mesh
with its specified sphere labels. Unlike control only at the outer samples,
the fixed common label now works on each entire attached domain. -/
theorem actual_frontier_batch {ι : Type} [Fintype ι] {a : E} (s : Stage {a} univ)
    (p : ι → S2) (q : ι → E) {η α β : ℝ} (near : ∀ i, dist (q i) (s.chart (p i).val) < η)
    {𝓑 : Set (Set E)} (hb : IsTopologicalBasis 𝓑) {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (hα : 0 < α) (hβ : 0 < β) :
    ∃ W O : ι → Set E,
      (∀ i, IsOpen (W i) ∧ O i ∈ 𝓑 ∧ (O i).Nonempty ∧ closure (O i) ⊆ W i \ s.carrier ∧
        s.chart (p i).val ∈ W i ∧ W i ⊆ euclideanInside ∩ ball (q i) (η+α/8) ∧
        diam (W i) < α/2 ∧ diam (s.chart.symm '' W i) < β/2 ∧
        ∀ y ∈ W i, dist y (s.chart (p i).val) < α/8 ∧ dist (s.chart.symm y) (p i).val < β/8) ∧
      ∃ (t : Stage {a} univ) (b : ActualPaidBlock Ω (⋃ i, W i) s t α β),
        Confined Finset.univ W b.physical ∧ s.carrier ⊆ t.carrier ∧
        ∀ i, (O i ∩ interior t.carrier).Nonempty := by
  classical
  let x (i : ι) := s.chart (p i).val
  let C := (Finset.univ : Finset ι).image x
  have fr (i : ι) : x i ∈ frontier s.carrier := s.boundary.subset (mem_image_of_mem s.chart (p i).property)
  have hC : (C : Set E) ⊆ frontier s.carrier := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact fr i
  obtain ⟨R⟩ := prepare s C hC hα hβ
  let j (i : ι) : ↥(C : Set E) := ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  let W (i : ι) := R.work (j i)
  have pick (i : ι) := unhit_basis_near s.pl.isPolyhedron.isClosed (W := W i) isOpen_ball
    (fr i) (mem_ball_self (R.positive (j i))) hb
  choose O hO hn sub using pick
  refine ⟨W,O,?_,?_⟩
  · intro i
    obtain ⟨hd,hi⟩ := R.diameters (j i) hα hβ
    refine ⟨isOpen_ball,hO i,hn i,sub i,mem_ball_self (R.positive _),?_,hd,hi,?_⟩
    · intro y hy
      refine ⟨(R.safe _ (ball_subset_closedBall hy)).1,mem_ball.mpr ?_⟩
      have hyx : dist y (x i) < α/8 := (mem_ball.mp hy).trans (R.size (j i))
      exact (dist_triangle_right y (q i) (x i)).trans_lt (by linarith [near i])
    · intro y hy
      refine ⟨(mem_ball.mp hy).trans (R.size (j i)),?_⟩
      simpa only [j,x,s.chart.symm_apply_apply] using R.source (j i) y (ball_subset_closedBall hy)
  · have hit (i : ι) (_hi : i ∈ (Finset.univ : Finset ι)) : (O i ∩ W i).Nonempty := by
      obtain ⟨y,hy⟩ := hn i
      exact ⟨y,hy,(sub i (subset_closure hy)).1⟩
    obtain ⟨t,b,conf,inc,served⟩ := R.serve_on s Subset.rfl (fun _ => rfl) hα hβ hΩ heΩ Finset.univ j O hit
    have eqS : (⋃ i ∈ (Finset.univ : Finset ι), R.work (j i)) = ⋃ i, W i := by simp [W]
    exact ⟨t,{b with physicalFix := eqS ▸ b.physicalFix},conf,inc,fun i => served i (Finset.mem_univ _)⟩

/-- Use the original finite outer certificate before choosing the actual
stage. One batch approximates every original boundary point by a hit inside
the new carrier, with the prescribed forward and inverse bills. -/
theorem original_paid_outer_net {𝓑 : Set (Set E)} (hb : IsTopologicalBasis 𝓑) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (Q : Finset E) (leb : ℝ), 0 < leb ∧ (Q : Set E) ⊆ range e ∧
      (∀ y ∈ range e, ∃ q ∈ Q, ball y leb ⊆ ball q μ) ∧
      ∀ a ∈ euclideanInside, ∀ {Ω : Set E}, IsOpen Ω → range e ⊆ Ω →
      ∀ ε α β : ℝ, 0 < ε → 0 < α → 0 < β →
      ∃ (s t : Stage {a} univ) (p : ↥(Q : Set E) → S2) (W O : ↥(Q : Set E) → Set E)
        (_b : ActualPaidBlock Ω (⋃ i, W i) s t α β),
        euclideanTile \ interior s.carrier ⊆ thickening ε (range e) ∧ s.carrier ⊆ t.carrier ∧
        (∀ i, O i ∈ 𝓑 ∧ (O i).Nonempty ∧ closure (O i) ⊆ W i \ s.carrier ∧
          (O i ∩ interior t.carrier).Nonempty ∧ diam (W i) < α/2 ∧ diam (s.chart.symm '' W i) < β/2 ∧
          ∀ y ∈ W i, dist y (s.chart (p i).val) < α/8 ∧ dist (s.chart.symm y) (p i).val < β/8) ∧
        range e ⊆ thickening (2*μ+α/8) (interior t.carrier) := by
  classical
  obtain ⟨Q,leb,hl,hQ,mesh,sel⟩ := finite_outer_certificate hb hμ
  refine ⟨Q,leb,hl,hQ,mesh,?_⟩
  intro a ha Ω hΩ heΩ ε α β hε hα hβ
  obtain ⟨_,s,_,_,_,_,_,_,thin,_,data⟩ := sel a ha ε μ β hε hμ hβ
  have get (i : ↥(Q : Set E)) := data i.val i.property
  choose p V B spec using get
  have near (i : ↥(Q : Set E)) : dist i.val (s.chart (p i).val) < μ :=
    ((spec i).2.2.2.2.2.2 i.val (spec i).2.1).1
  obtain ⟨W,O,geo,t,b,_,inc,served⟩ := actual_frontier_batch s p Subtype.val near hb hΩ heΩ hα hβ
  refine ⟨s,t,p,W,O,b,thin,inc,?_,?_⟩
  · intro i
    obtain ⟨_,hO,hn,sub,_,_,hd,hi,rect⟩ := geo i
    exact ⟨hO,hn,sub,served i,hd,hi,rect⟩
  · intro y hy
    obtain ⟨q,hq,close⟩ := mesh y hy
    let i : ↥(Q : Set E) := ⟨q,hq⟩
    obtain ⟨z,hz,hzI⟩ := served i
    obtain ⟨_,_,_,sub,_,nearQ,_⟩ := geo i
    have hzq : dist z q < μ + α/8 := (nearQ (sub (subset_closure hz)).1).2
    have hyq : dist y q < μ := close (mem_ball_self hl)
    exact mem_thickening_iff.mpr ⟨z,hzI,(dist_triangle_right y z q).trans_lt (by linarith)⟩

end RauzyN4.BingPaidOuterSamples
