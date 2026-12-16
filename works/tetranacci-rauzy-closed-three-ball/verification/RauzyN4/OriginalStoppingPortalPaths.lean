import RauzyN4.OriginalStoppingCellStars

/-! Actual local paths supplied by an interior portal between complete stopping
cells.  The portal is an explicit point of the *closed* cell intersection that
also lies in the original open interior and in the prescribed metric ball.
Regular-closedness is used only to approach that point through each genuine
cell interior; no closed-intersection point is treated as an interior point of
either cell. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.OriginalStopping
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/- A regular-closed, path-connected cell can be joined from a closure point to
   any chosen interior point inside an open set, provided the whole cell is in
   the metric ball part of that open set. -/
theorem planeCell_join_from_portal
    (ε : ℝ) (x : stablePlane) (blocks : Blocks)
    (hball : planeCell blocks ⊆ Metric.ball x ε)
    {p y : stablePlane}
    (hp : p ∈ planeCell blocks ∩
      (interior (planeTranslate 0) ∩ Metric.ball x ε))
    (hy : y ∈ interior (planeCell blocks)) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) p y := by
  let U : Set stablePlane := interior (planeTranslate 0) ∩ Metric.ball x ε
  have hU : IsOpen U := by
    dsimp [U]
    exact isOpen_interior.inter Metric.isOpen_ball
  have hpU : p ∈ U := hp.2
  have hpCell : p ∈ planeCell blocks := hp.1
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  have join_cell : ∀ (q : stablePlane) (u : stablePlane),
      q ∈ planeCell blocks → q ∈ U →
      u ∈ interior (planeCell blocks) →
      JoinedIn U q u := by
    intro q u hq hqU hu
    have hqClosure : q ∈ closure (interior (planeCell blocks)) := by
      rw [planeCell_regular_closed blocks]
      exact hq
    obtain ⟨V, ⟨hV, hVpath⟩, hVU⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis q).mem_iff.mp
        (hU.mem_nhds hqU)
    obtain ⟨r, hrV, hrCell⟩ := mem_closure_iff_nhds.mp hqClosure V hV
    have hqr : JoinedIn U q r :=
      (hVpath.joinedIn q (mem_of_mem_nhds hV) r hrV).mono hVU
    have hCellU : interior (planeCell blocks) ⊆ U := by
      intro t ht
      change t ∈ interior (planeTranslate 0) ∩ Metric.ball x ε
      exact ⟨planeCell_interior_subset_original blocks ht,
        hball (interior_subset ht)⟩
    have hru : JoinedIn U r u :=
      ((planeCell_interior_isPathConnected blocks).joinedIn r hrCell u hu).mono hCellU
    exact hqr.trans hru
  have hpy : JoinedIn U p y := join_cell p y hpCell hpU hy
  simpa [U] using hpy

/- The two interior pieces are joined through the same portal.  Their
   interiors need not meet each other, and the portal need not lie in either
   interior. -/
theorem planeCells_portal_joinedIn
    (ε : ℝ) (x : stablePlane) (blocks₁ blocks₂ : Blocks)
    (h₁ball : planeCell blocks₁ ⊆ Metric.ball x ε)
    (h₂ball : planeCell blocks₂ ⊆ Metric.ball x ε)
    {p : stablePlane}
    (hp : p ∈ (planeCell blocks₁ ∩ planeCell blocks₂) ∩
      (interior (planeTranslate 0) ∩ Metric.ball x ε))
    {y z : stablePlane}
    (hy : y ∈ interior (planeCell blocks₁))
    (hz : z ∈ interior (planeCell blocks₂)) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z := by
  have hpy := planeCell_join_from_portal ε x blocks₁ h₁ball
    ⟨hp.1.1, hp.2⟩ hy
  have hpz := planeCell_join_from_portal ε x blocks₂ h₂ball
    ⟨hp.1.2, hp.2⟩ hz
  exact hpy.symm.trans hpz

/- Concrete stopping-layer version.  The first cell is centered at `x`; the
   accepted radius-two enclosure for a genuine closed cell overlap supplies the
   metric-ball hypothesis for the second cell. -/
theorem stopping_cells_portal_joinedIn_of_stopsAt
    (n : ℕ) (ε : ℝ) (x : stablePlane)
    (blocks₁ blocks₂ : Blocks)
    (hs₁ : StopsAt (16*n) blocks₁) (hs₂ : StopsAt (16*n) blocks₂)
    (hx : x ∈ planeCell blocks₁)
    (hε : 2*(18*(1/9 : ℝ)^n) < ε)
    {p : stablePlane}
    (hp : p ∈ (planeCell blocks₁ ∩ planeCell blocks₂) ∩
      interior (planeTranslate 0))
    {y z : stablePlane}
    (hy : y ∈ interior (planeCell blocks₁))
    (hz : z ∈ interior (planeCell blocks₂)) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z := by
  have hdouble : 2*((1/9 : ℝ)^n*18) < ε := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hε
  have hnonneg : 0 ≤ (1/9 : ℝ)^n*18 := by positivity
  have hsingle : (1/9 : ℝ)^n*18 < ε := by
    nlinarith [hdouble, hnonneg]
  have h₁ball : planeCell blocks₁ ⊆ Metric.ball x ε :=
    (planeCell_subset_closedBall_of_stopsAt n blocks₁ hs₁ hx).trans
      (Metric.closedBall_subset_ball hsingle)
  have h₁₂ : (planeCell blocks₁ ∩ planeCell blocks₂).Nonempty :=
    ⟨p, hp.1⟩
  have h₂closed : planeCell blocks₂ ⊆
      Metric.closedBall x (2*((1/9 : ℝ)^n*18)) :=
    planeCell_overlap_subset_closedBall_of_stopsAt n blocks₁ blocks₂ hs₁ hs₂ hx h₁₂
  have h₂ball : planeCell blocks₂ ⊆ Metric.ball x ε :=
    h₂closed.trans (Metric.closedBall_subset_ball hdouble)
  exact planeCells_portal_joinedIn ε x blocks₁ blocks₂ h₁ball h₂ball ⟨hp.1, hp.2, h₁ball hp.1.1⟩ hy hz

/- Both endpoints may themselves lie on the cell boundary.  Their membership
   in the original open target, together with regular closure, suffices. -/
theorem planeCell_open_part_joinedIn
    (ε : ℝ) (x : stablePlane) (blocks : Blocks)
    (hball : planeCell blocks ⊆ Metric.ball x ε)
    {p y : stablePlane}
    (hp : p ∈ planeCell blocks ∩ interior (planeTranslate 0))
    (hy : y ∈ planeCell blocks ∩ interior (planeTranslate 0)) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) p y := by
  obtain ⟨u, hu⟩ := (planeCell_interior_isPathConnected blocks).nonempty
  have hpu := planeCell_join_from_portal ε x blocks hball
    ⟨hp.1, hp.2, hball hp.1⟩ hu
  have hyu := planeCell_join_from_portal ε x blocks hball
    ⟨hy.1, hy.2, hball hy.1⟩ hu
  exact hpu.trans hyu.symm

theorem planeCells_portal_all_points_joinedIn
    (ε : ℝ) (x : stablePlane) (a b : Blocks)
    (haball : planeCell a ⊆ Metric.ball x ε)
    (hbball : planeCell b ⊆ Metric.ball x ε)
    {p y z : stablePlane}
    (hp : p ∈ (planeCell a ∩ planeCell b) ∩ interior (planeTranslate 0))
    (hy : y ∈ planeCell a ∩ interior (planeTranslate 0))
    (hz : z ∈ planeCell b ∩ interior (planeTranslate 0)) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z := by
  exact (planeCell_open_part_joinedIn ε x a haball hy ⟨hp.1.1, hp.2⟩).trans
    (planeCell_open_part_joinedIn ε x b hbball ⟨hp.1.2, hp.2⟩ hz)

theorem stopping_portal_all_points_joinedIn_of_stopsAt
    (n : ℕ) (ε : ℝ) (x : stablePlane) (a b : Blocks)
    (ha : StopsAt (16*n) a) (hb : StopsAt (16*n) b)
    (hx : x ∈ planeCell a) (hε : 2*((1/9 : ℝ)^n*18) < ε)
    {p y z : stablePlane}
    (hp : p ∈ (planeCell a ∩ planeCell b) ∩ interior (planeTranslate 0))
    (hy : y ∈ planeCell a ∩ interior (planeTranslate 0))
    (hz : z ∈ planeCell b ∩ interior (planeTranslate 0)) :
    JoinedIn (interior (planeTranslate 0) ∩ Metric.ball x ε) y z := by
  have hnonneg : 0 ≤ (1/9 : ℝ)^n*18 := by positivity
  have hsingle : (1/9 : ℝ)^n*18 < ε := by linarith
  have haball : planeCell a ⊆ Metric.ball x ε :=
    (planeCell_subset_closedBall_of_stopsAt n a ha hx).trans
      (Metric.closedBall_subset_ball hsingle)
  have hbball : planeCell b ⊆ Metric.ball x ε :=
    (planeCell_overlap_subset_closedBall_of_stopsAt n a b ha hb hx ⟨p, hp.1⟩).trans
      (Metric.closedBall_subset_ball hε)
  exact planeCells_portal_all_points_joinedIn ε x a b haball hbball hp hy hz

end RauzyN4.OriginalStopping
