import RauzyN4.PinnedLoopCompatible
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing
import Mathlib.Topology.Piecewise

/-! A supported ambient matching of two proper PL disks in the same PL ball.
The two complementary balls and their outer boundary matching are constructed
internally. No splitting, ambient-extension, or disk-disjointness certificate
is an input. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingClosedCellSuccessorProper

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Triangle := Fin 3 → ℝ

private theorem frontier_of_closed_split
    {B A C D : Set E3} (hA : IsClosed A) (hC : IsClosed C)
    (hcover : A ∪ C = B) (hinter : A ∩ C = D)
    (hD : D ⊆ frontier A) :
    frontier A = D ∪ (A ∩ frontier B) := by
  have hAB : A ⊆ B := subset_union_left.trans hcover.subset
  apply Subset.antisymm
  · intro x hx
    have hxA : x ∈ A := hA.frontier_subset hx
    by_cases hxC : x ∈ C
    · exact Or.inl (hinter.subset ⟨hxA, hxC⟩)
    · right
      refine ⟨hxA, subset_closure (hAB hxA), ?_⟩
      intro hxB
      have hO : IsOpen (Cᶜ ∩ interior B) :=
        hC.isOpen_compl.inter isOpen_interior
      have hOA : Cᶜ ∩ interior B ⊆ A := by
        intro y hy
        exact (hcover.symm.subset (interior_subset hy.2)).resolve_right hy.1
      exact hx.2 (interior_maximal hOA hO ⟨hxC, hxB⟩)
  · rintro x (hxD | hx)
    · exact hD hxD
    · rw [hA.frontier_eq]
      exact ⟨hx.1, fun hxi => hx.2.2 (interior_mono hAB hxi)⟩

private theorem outer_disk_of_split
    {B A D J : Set E3} (hA : IsPLBall 3 A)
    {r : Triangle → E3}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hrim : r '' stdSimplexBoundary 2 = J)
    (htrace : D ∩ frontier B = J)
    (hDA : D ⊆ frontier A)
    (hfront : frontier A = D ∪ (A ∩ frontier B)) :
    ∃ q : Triangle → E3,
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (A ∩ frontier B) ∧
      q '' stdSimplexBoundary 2 = J := by
  let C := closure (frontier A \ D)
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hC : IsPLBall 2 C := hA.isPLSphere_frontier.isPLBall_closure_sdiff hD hDA
  have hDC : D ∩ C = J := by
    exact (hA.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary
      hr hDA).trans hrim
  have hCouter : C ⊆ A ∩ frontier B := by
    apply closure_minimal _ (hA.isPolyhedron.isClosed.inter isClosed_frontier)
    intro x hx
    exact (hfront.subset hx.1).resolve_left hx.2
  have houterC : A ∩ frontier B ⊆ C := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact (hDC.symm.subset (htrace.subset ⟨hxD, hx.2⟩)).2
    · exact subset_closure ⟨hfront.symm.subset (Or.inr hx), hxD⟩
  have hCeq : C = A ∩ frontier B := Subset.antisymm hCouter houterC
  obtain ⟨q, hq⟩ := hC
  have hqJ : q '' stdSimplexBoundary 2 = J := by
    calc
      q '' stdSimplexBoundary 2 = C ∩ D :=
        hA.isPLSphere_frontier.image_stdSimplexBoundary_complement hD hDA hq
      _ = J := (inter_comm C D).trans hDC
  exact ⟨q, hCeq ▸ hq, hqJ⟩

private structure DiskSplit (B D J : Set E3) where
  left : Set E3
  right : Set E3
  left_ball : IsPLBall 3 left
  right_ball : IsPLBall 3 right
  cover : left ∪ right = B
  meet : left ∩ right = D
  disk_left_front : D ⊆ frontier left
  disk_right_front : D ⊆ frontier right
  left_front : frontier left = D ∪ (left ∩ frontier B)
  right_front : frontier right = D ∪ (right ∩ frontier B)
  outer_cover : (left ∩ frontier B) ∪ (right ∩ frontier B) = frontier B
  outer_meet : (left ∩ frontier B) ∩ (right ∩ frontier B) = J
  left_chart : Triangle → E3
  right_chart : Triangle → E3
  left_chart_pl : IsPLHomeomorphOn left_chart (stdSimplex ℝ (Fin 3))
    (left ∩ frontier B)
  right_chart_pl : IsPLHomeomorphOn right_chart (stdSimplex ℝ (Fin 3))
    (right ∩ frontier B)
  left_rim : left_chart '' stdSimplexBoundary 2 = J
  right_rim : right_chart '' stdSimplexBoundary 2 = J

private theorem exists_disk_split
    {B D J : Set E3} (hB : IsPLBall 3 B)
    {r : Triangle → E3}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDB : D ⊆ B) (hrim : r '' stdSimplexBoundary 2 = J)
    (htrace : D ∩ frontier B = J) : Nonempty (DiskSplit B D J) := by
  obtain ⟨A, C, hA, hC, hcover, hinter, hDA, hDC⟩ :=
    hB.exists_pair_union_eq_inter_eq_of_boundary_trace hr hDB
      (htrace.trans hrim.symm)
  have hfrontA := frontier_of_closed_split hA.isPolyhedron.isClosed
    hC.isPolyhedron.isClosed hcover hinter hDA
  have hfrontC := frontier_of_closed_split hC.isPolyhedron.isClosed
    hA.isPolyhedron.isClosed ((union_comm C A).trans hcover)
      ((inter_comm C A).trans hinter) hDC
  obtain ⟨a, ha, haJ⟩ := outer_disk_of_split hA hr hrim htrace hDA hfrontA
  obtain ⟨c, hc, hcJ⟩ := outer_disk_of_split hC hr hrim htrace hDC hfrontC
  have houterCover : (A ∩ frontier B) ∪ (C ∩ frontier B) = frontier B := by
    apply Subset.antisymm (union_subset inter_subset_right inter_subset_right)
    intro x hx
    have hxB : x ∈ B := hB.isPolyhedron.isClosed.frontier_subset hx
    rcases hcover.symm.subset hxB with hxA | hxC
    · exact Or.inl ⟨hxA, hx⟩
    · exact Or.inr ⟨hxC, hx⟩
  have houterMeet : (A ∩ frontier B) ∩ (C ∩ frontier B) = J := by
    calc
      (A ∩ frontier B) ∩ (C ∩ frontier B) = (A ∩ C) ∩ frontier B := by
        ext x
        simp only [mem_inter_iff]
        tauto
      _ = J := by rw [hinter, htrace]
  exact ⟨{
    left := A
    right := C
    left_ball := hA
    right_ball := hC
    cover := hcover
    meet := hinter
    disk_left_front := hDA
    disk_right_front := hDC
    left_front := hfrontA
    right_front := hfrontC
    outer_cover := houterCover
    outer_meet := houterMeet
    left_chart := a
    right_chart := c
    left_chart_pl := ha
    right_chart_pl := hc
    left_rim := haJ
    right_rim := hcJ }⟩

private def DiskSplit.swap {B D J : Set E3} (s : DiskSplit B D J) :
    DiskSplit B D J where
  left := s.right
  right := s.left
  left_ball := s.right_ball
  right_ball := s.left_ball
  cover := (union_comm _ _).trans s.cover
  meet := (inter_comm _ _).trans s.meet
  disk_left_front := s.disk_right_front
  disk_right_front := s.disk_left_front
  left_front := s.right_front
  right_front := s.left_front
  outer_cover := (union_comm _ _).trans s.outer_cover
  outer_meet := (inter_comm _ _).trans s.outer_meet
  left_chart := s.right_chart
  right_chart := s.left_chart
  left_chart_pl := s.right_chart_pl
  right_chart_pl := s.left_chart_pl
  left_rim := s.right_rim
  right_rim := s.left_rim

private theorem align_closed_disk_partitions
    {S J A₀ A₁ B₀ B₁ : Set E3}
    (hAcov : A₀ ∪ A₁ = S) (hAmeet : A₀ ∩ A₁ = J)
    (hA₀ : IsPreconnected (A₀ \ J)) (hA₁ : IsPreconnected (A₁ \ J))
    (hAcl₀ : closure (A₀ \ J) = A₀) (hAcl₁ : closure (A₁ \ J) = A₁)
    (hB₀ : IsClosed B₀) (hB₁ : IsClosed B₁)
    (hBcov : B₀ ∪ B₁ = S) (hBmeet : B₀ ∩ B₁ = J)
    (hBne₀ : (B₀ \ J).Nonempty) (hBne₁ : (B₁ \ J).Nonempty) :
    (A₀ = B₀ ∧ A₁ = B₁) ∨ (A₀ = B₁ ∧ A₁ = B₀) := by
  have side {A : Set E3} (hAS : A ⊆ S)
      (hA : IsPreconnected (A \ J)) (hAcl : closure (A \ J) = A) :
      A ⊆ B₀ ∨ A ⊆ B₁ := by
    have hsub : A \ J ⊆ B₀ ∪ B₁ := sdiff_subset.trans (hAS.trans hBcov.symm.subset)
    have hnone : (A \ J) ∩ (B₀ ∩ B₁) = ∅ := by
      rw [hBmeet]
      ext x
      simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false]
      tauto
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hA
      B₀ B₁ hB₀ hB₁ hsub hnone with h | h
    · exact Or.inl (hAcl ▸ closure_minimal h hB₀)
    · exact Or.inr (hAcl ▸ closure_minimal h hB₁)
  have equalities (h₀ : A₀ ⊆ B₀) (h₁ : A₁ ⊆ B₁) :
      A₀ = B₀ ∧ A₁ = B₁ := by
    constructor
    · refine Subset.antisymm h₀ ?_
      intro x hx
      rcases hAcov.symm.subset (hBcov.subset (Or.inl hx)) with hxA | hxA
      · exact hxA
      · exact (hAmeet.symm.subset (hBmeet.subset ⟨hx, h₁ hxA⟩)).1
    · refine Subset.antisymm h₁ ?_
      intro x hx
      rcases hAcov.symm.subset (hBcov.subset (Or.inr hx)) with hxA | hxA
      · exact (hAmeet.symm.subset (hBmeet.subset ⟨h₀ hxA, hx⟩)).2
      · exact hxA
  rcases side (subset_union_left.trans hAcov.subset) hA₀ hAcl₀ with h₀ | h₀
  · rcases side (subset_union_right.trans hAcov.subset) hA₁ hAcl₁ with h₁ | h₁
    · obtain ⟨x, hxB, hxJ⟩ := hBne₁
      have hxA : x ∈ A₀ ∪ A₁ := hAcov.symm.subset (hBcov.subset (Or.inr hxB))
      exact (hxJ (hBmeet.subset ⟨(union_subset h₀ h₁) hxA, hxB⟩)).elim
    · exact Or.inl (equalities h₀ h₁)
  · rcases side (subset_union_right.trans hAcov.subset) hA₁ hAcl₁ with h₁ | h₁
    · right
      constructor
      · refine Subset.antisymm h₀ ?_
        intro x hx
        rcases hAcov.symm.subset (hBcov.subset (Or.inr hx)) with hxA | hxA
        · exact hxA
        · exact (hAmeet.symm.subset (hBmeet.subset ⟨h₁ hxA, hx⟩)).1
      · refine Subset.antisymm h₁ ?_
        intro x hx
        rcases hAcov.symm.subset (hBcov.subset (Or.inl hx)) with hxA | hxA
        · exact (hAmeet.symm.subset (hBmeet.subset ⟨hx, h₀ hxA⟩)).2
        · exact hxA
    · obtain ⟨x, hxB, hxJ⟩ := hBne₀
      have hxA : x ∈ A₀ ∪ A₁ := hAcov.symm.subset (hBcov.subset (Or.inl hxB))
      exact (hxJ (hBmeet.subset ⟨hxB, (union_subset h₀ h₁) hxA⟩)).elim

private theorem disk_outer_trace {B D A J : Set E3}
    (hDA : D ⊆ A) (htrace : D ∩ frontier B = J) :
    D ∩ (A ∩ frontier B) = J := by
  calc
    D ∩ (A ∩ frontier B) = D ∩ frontier B := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hDA hx.1, hx.2⟩⟩
    _ = J := htrace

private theorem extend_matched_side
    {A C D₀ D₁ E J : Set E3}
    (hA : IsPLBall 3 A) (hC : IsPLBall 3 C)
    (hE : IsPolyhedron E) {k : E3 → E3}
    (hk : IsPLHomeomorphOn k D₀ D₁) (hkJ : EqOn k id J)
    (hD₀ : IsPolyhedron D₀)
    (hfrontA : frontier A = D₀ ∪ E)
    (hfrontC : frontier C = D₁ ∪ E)
    (hinter₀ : D₀ ∩ E = J) (hinter₁ : D₁ ∩ E = J) :
    ∃ F : E3 → E3, IsPLHomeomorphOn F A C ∧
      EqOn F k D₀ ∧ EqOn F id E := by
  have hagree : EqOn k id (D₀ ∩ E) := fun x hx => hkJ (hinter₀.subset hx)
  have hsurj : SurjOn k (D₀ ∩ E) (D₁ ∩ E) := by
    intro y hy
    have hyJ : y ∈ J := hinter₁.subset hy
    exact ⟨y, hinter₀.symm.subset hyJ, hkJ hyJ⟩
  obtain ⟨b, hb, hbk, hbid⟩ := exists_isPLHomeomorphOn_union hD₀ hE
    hk hE.isPLHomeomorphOn_id hagree hsurj
  obtain ⟨a, ha⟩ := hA
  obtain ⟨c, hc⟩ := hC
  have hb' : IsPLHomeomorphOn b
      (a '' stdSimplexBoundary 3) (c '' stdSimplexBoundary 3) := by
    rw [ha.image_stdSimplexBoundary_eq_frontier,
      hc.image_stdSimplexBoundary_eq_frontier, hfrontA, hfrontC]
    exact hb
  obtain ⟨F, hF, hFb⟩ :=
    exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary ha hc hb'
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    have hxfront : x ∈ a '' stdSimplexBoundary 3 := by
      rw [ha.image_stdSimplexBoundary_eq_frontier, hfrontA]
      exact Or.inl hx
    exact (hFb hxfront).trans (hbk hx)
  · intro x hx
    have hxfront : x ∈ a '' stdSimplexBoundary 3 := by
      rw [ha.image_stdSimplexBoundary_eq_frontier, hfrontA]
      exact Or.inr hx
    exact (hFb hxfront).trans (hbid hx)

private theorem match_aligned_splits
    {B D₀ D₁ J : Set E3}
    (s : DiskSplit B D₀ J) (t : DiskSplit B D₁ J)
    (hleft : s.left ∩ frontier B = t.left ∩ frontier B)
    (hright : s.right ∩ frontier B = t.right ∩ frontier B)
    (htrace₀ : D₀ ∩ frontier B = J) (htrace₁ : D₁ ∩ frontier B = J)
    (hD₀ : IsPolyhedron D₀) {k : E3 → E3}
    (hk : IsPLHomeomorphOn k D₀ D₁) (hkJ : EqOn k id J) :
    ∃ F : E3 → E3, IsPLHomeomorphOn F B B ∧
      EqOn F id (frontier B) ∧ EqOn F k D₀ := by
  have hD₀sl : D₀ ⊆ s.left :=
    s.disk_left_front.trans s.left_ball.isPolyhedron.isClosed.frontier_subset
  have hD₀sr : D₀ ⊆ s.right :=
    s.disk_right_front.trans s.right_ball.isPolyhedron.isClosed.frontier_subset
  have hD₁tl : D₁ ⊆ t.left :=
    t.disk_left_front.trans t.left_ball.isPolyhedron.isClosed.frontier_subset
  have hD₁tr : D₁ ⊆ t.right :=
    t.disk_right_front.trans t.right_ball.isPolyhedron.isClosed.frontier_subset
  have hEL : IsPolyhedron (s.left ∩ frontier B) :=
    (show IsPLBall 2 (s.left ∩ frontier B) from
      ⟨s.left_chart, s.left_chart_pl⟩).isPolyhedron
  have hER : IsPolyhedron (s.right ∩ frontier B) :=
    (show IsPLBall 2 (s.right ∩ frontier B) from
      ⟨s.right_chart, s.right_chart_pl⟩).isPolyhedron
  have htL : frontier t.left = D₁ ∪ (s.left ∩ frontier B) := by
    rw [hleft]
    exact t.left_front
  have htR : frontier t.right = D₁ ∪ (s.right ∩ frontier B) := by
    rw [hright]
    exact t.right_front
  have hD₁L : D₁ ∩ (s.left ∩ frontier B) = J := by
    rw [hleft]
    exact disk_outer_trace hD₁tl htrace₁
  have hD₁R : D₁ ∩ (s.right ∩ frontier B) = J := by
    rw [hright]
    exact disk_outer_trace hD₁tr htrace₁
  obtain ⟨F₀, hF₀, hF₀k, hF₀id⟩ := extend_matched_side
    s.left_ball t.left_ball hEL hk hkJ hD₀ s.left_front htL
      (disk_outer_trace hD₀sl htrace₀) hD₁L
  obtain ⟨F₁, hF₁, hF₁k, hF₁id⟩ := extend_matched_side
    s.right_ball t.right_ball hER hk hkJ hD₀ s.right_front htR
      (disk_outer_trace hD₀sr htrace₀) hD₁R
  have hagree : EqOn F₀ F₁ (s.left ∩ s.right) := by
    intro x hx
    exact (hF₀k (s.meet.subset hx)).trans (hF₁k (s.meet.subset hx)).symm
  have hsurj : SurjOn F₀ (s.left ∩ s.right) (t.left ∩ t.right) := by
    rw [s.meet, t.meet]
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hk.bijOn.surjOn hy
    exact ⟨x, hx, (hF₀k hx).trans hxy⟩
  obtain ⟨F, hF, hFL, hFR⟩ := exists_isPLHomeomorphOn_union
    s.left_ball.isPolyhedron s.right_ball.isPolyhedron hF₀ hF₁ hagree hsurj
  rw [s.cover, t.cover] at hF
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    rcases s.outer_cover.symm.subset hx with hxL | hxR
    · exact (hFL hxL.1).trans (hF₀id hxL)
    · exact (hFR hxR.1).trans (hF₁id hxR)
  · intro x hx
    exact (hFL (hD₀sl hx)).trans (hF₀k hx)

private theorem piecewise_eq_id_off_interior
    {B : Set E3} (hB : IsClosed B) {f : E3 → E3}
    (hfix : EqOn f id (frontier B)) :
    EqOn (B.piecewise f id) id (interior B)ᶜ := by
  classical
  intro x hx
  by_cases hxB : x ∈ B
  · rw [piecewise_eq_of_mem B f id hxB]
    apply hfix
    rw [hB.frontier_eq]
    exact ⟨hxB, hx⟩
  · exact piecewise_eq_of_notMem B f id hxB

private theorem continuous_extension_by_identity
    {B : Set E3} (hB : IsClosed B) {f : E3 → E3}
    (hf : ContinuousOn f B) (hfix : EqOn f id (frontier B)) :
    Continuous (B.piecewise f id) := by
  classical
  have hinside : EqOn (B.piecewise f id) f B :=
    fun x hx => piecewise_eq_of_mem B f id hx
  have houtside := piecewise_eq_id_off_interior hB hfix
  have hcont : ContinuousOn (B.piecewise f id) (B ∪ (interior B)ᶜ) :=
    (hf.congr hinside).union_of_isClosed
      (continuous_id.continuousOn.congr houtside) hB isOpen_interior.isClosed_compl
  have hcover : B ∪ (interior B)ᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ interior B
    · exact Or.inl (interior_subset hx)
    · exact Or.inr hx
  rw [hcover] at hcont
  exact continuousOn_univ.mp hcont

theorem extend_ball_matching_to_ambient
    {B : Set E3} (hB : IsPolyhedron B) {f : E3 → E3}
    (hf : IsPLHomeomorphOn f B B) (hfix : EqOn f id (frontier B)) :
    ∃ H : E3 ≃ₜ E3, IsPLHomeomorphOn H B B ∧ EqOn H f B ∧
      EqOn H id (interior B)ᶜ ∧ EqOn H.symm id (interior B)ᶜ := by
  classical
  let back := Function.invFunOn f B
  let F := B.piecewise f id
  let G := B.piecewise back id
  have hfB : EqOn F f B := fun x hx => piecewise_eq_of_mem B f id hx
  have hgB : EqOn G back B := fun x hx => piecewise_eq_of_mem B back id hx
  have hback : EqOn back id (frontier B) := by
    intro x hx
    have h := hf.bijOn.invOn_invFunOn.1 (hB.isClosed.frontier_subset hx)
    change back (f x) = x at h
    rw [hfix hx] at h
    exact h
  have hGF : Function.LeftInverse G F := by
    intro x
    by_cases hx : x ∈ B
    · rw [hfB hx, hgB (hf.bijOn.mapsTo hx)]
      exact hf.bijOn.invOn_invFunOn.1 hx
    · have hFx : F x = x := piecewise_eq_of_notMem B f id hx
      rw [hFx]
      exact piecewise_eq_of_notMem B back id hx
  have hFG : Function.RightInverse G F := by
    intro x
    by_cases hx : x ∈ B
    · rw [hgB hx, hfB (hf.symm.bijOn.mapsTo hx)]
      exact hf.bijOn.invOn_invFunOn.2 hx
    · have hGx : G x = x := piecewise_eq_of_notMem B back id hx
      rw [hGx]
      exact piecewise_eq_of_notMem B f id hx
  let H : E3 ≃ₜ E3 := {
    toFun := F
    invFun := G
    left_inv := hGF
    right_inv := hFG
    continuous_toFun := continuous_extension_by_identity hB.isClosed
      hf.isPiecewiseAffineOn.continuousOn hfix
    continuous_invFun := continuous_extension_by_identity hB.isClosed
      hf.isPiecewiseAffineOn_invFunOn.continuousOn hback }
  have hHF : EqOn H f B := hfB
  have hbij : BijOn H B B := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hHF hx]
      exact hf.bijOn.mapsTo hx
    · intro x hx y hy hxy
      apply hf.bijOn.injOn hx hy
      rw [← hHF hx, ← hHF hy]
      exact hxy
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hf.bijOn.surjOn hy
      exact ⟨x, hx, (hHF hx).trans hxy⟩
  have hPL : IsPLHomeomorphOn H B B :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hB
      (hf.isPiecewiseAffineOn.congr hHF) hbij
  exact ⟨H, hPL, hHF, piecewise_eq_id_off_interior hB.isClosed hfix,
    piecewise_eq_id_off_interior hB.isClosed hback⟩

/-- Any two proper PL disks with the same complete rim in one PL three-ball
are matched by an ambient homeomorphism supported in its interior. The
complementary three-balls and the alignment of their outer disks are produced
inside the proof, even when the two input disks intersect. -/
theorem exists_supported_ambient_homeomorph_matching_proper_disks
    {B D₀ D₁ : Set E3} (hB : IsPLBall 3 B)
    {r₀ r₁ : Triangle → E3}
    (hr₀ : IsPLHomeomorphOn r₀ (stdSimplex ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (stdSimplex ℝ (Fin 3)) D₁)
    (hD₀B : D₀ ⊆ B) (hD₁B : D₁ ⊆ B)
    (htrace₀ : D₀ ∩ frontier B = r₀ '' stdSimplexBoundary 2)
    (htrace₁ : D₁ ∩ frontier B = r₁ '' stdSimplexBoundary 2)
    (hrim : r₀ '' stdSimplexBoundary 2 = r₁ '' stdSimplexBoundary 2) :
    ∃ H : E3 ≃ₜ E3,
      IsPLHomeomorphOn H B B ∧
      EqOn H id (interior B)ᶜ ∧
      EqOn H.symm id (interior B)ᶜ ∧
      EqOn H id (frontier B) ∧
      H '' B = B ∧ H '' D₀ = D₁ := by
  classical
  let J := r₀ '' stdSimplexBoundary 2
  have htrace₁J : D₁ ∩ frontier B = J := htrace₁.trans hrim.symm
  obtain ⟨s⟩ := exists_disk_split hB hr₀ hD₀B rfl htrace₀
  obtain ⟨t⟩ := exists_disk_split hB hr₁ hD₁B hrim.symm htrace₁J
  have hJ : IsPolyhedron J := hr₀.isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hid : IsPLHomeomorphOn (id : E3 → E3)
      (r₀ '' stdSimplexBoundary 2) (r₁ '' stdSimplexBoundary 2) := by
    rw [← hrim]
    exact hJ.isPLHomeomorphOn_id
  obtain ⟨k, hk, hkJ⟩ :=
    exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hr₀ hr₁ hid
  have hconnL : IsPreconnected ((s.left ∩ frontier B) \ J) := by
    simpa only [s.left_rim] using
      s.left_chart_pl.isConnected_sdiff_image_stdSimplexBoundary.isPreconnected
  have hconnR : IsPreconnected ((s.right ∩ frontier B) \ J) := by
    simpa only [s.right_rim] using
      s.right_chart_pl.isConnected_sdiff_image_stdSimplexBoundary.isPreconnected
  have hclL : closure ((s.left ∩ frontier B) \ J) = s.left ∩ frontier B := by
    simpa only [s.left_rim] using
      s.left_chart_pl.closure_sdiff_image_stdSimplexBoundary
  have hclR : closure ((s.right ∩ frontier B) \ J) = s.right ∩ frontier B := by
    simpa only [s.right_rim] using
      s.right_chart_pl.closure_sdiff_image_stdSimplexBoundary
  have htL : IsPLBall 2 (t.left ∩ frontier B) := ⟨t.left_chart, t.left_chart_pl⟩
  have htR : IsPLBall 2 (t.right ∩ frontier B) := ⟨t.right_chart, t.right_chart_pl⟩
  have hneL : ((t.left ∩ frontier B) \ J).Nonempty := by
    simpa only [t.left_rim] using
      t.left_chart_pl.isConnected_sdiff_image_stdSimplexBoundary.nonempty
  have hneR : ((t.right ∩ frontier B) \ J).Nonempty := by
    simpa only [t.right_rim] using
      t.right_chart_pl.isConnected_sdiff_image_stdSimplexBoundary.nonempty
  have halign := align_closed_disk_partitions s.outer_cover s.outer_meet
    hconnL hconnR hclL hclR htL.isPolyhedron.isClosed htR.isPolyhedron.isClosed
      t.outer_cover t.outer_meet hneL hneR
  have hD₀ : IsPolyhedron D₀ := (show IsPLBall 2 D₀ from ⟨r₀, hr₀⟩).isPolyhedron
  have hex : ∃ F : E3 → E3, IsPLHomeomorphOn F B B ∧
      EqOn F id (frontier B) ∧ EqOn F k D₀ := by
    rcases halign with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact match_aligned_splits s t hL hR htrace₀ htrace₁J hD₀ hk hkJ
    · exact match_aligned_splits s t.swap hL hR htrace₀ htrace₁J hD₀ hk hkJ
  obtain ⟨F, hF, hFfront, hFk⟩ := hex
  obtain ⟨H, hH, hHF, hHout, hHinv⟩ :=
    extend_ball_matching_to_ambient hB.isPolyhedron hF hFfront
  refine ⟨H, hH, hHout, hHinv, ?_, hH.image_eq, ?_⟩
  · intro x hx
    exact hHout hx.2
  · calc
      H '' D₀ = F '' D₀ := (hHF.mono hD₀B).image_eq
      _ = k '' D₀ := hFk.image_eq
      _ = D₁ := hk.image_eq

end RauzyN4.BingClosedCellSuccessorProper
