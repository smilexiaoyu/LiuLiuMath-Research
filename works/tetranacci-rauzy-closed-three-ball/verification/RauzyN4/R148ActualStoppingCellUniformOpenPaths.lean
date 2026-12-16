import RauzyN4.R148OriginalInteriorM0
import RauzyN4.R148ActualSphereSides
import RauzyN4.OriginalStoppingCylinders
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
Uniform open paths in actual stopping cells, obtained from the existing actual M0.

The existing original-interior M0 theorem controls the open interior near every
point of its compact closed carrier, including boundary points. A Lebesgue
number makes this control uniform over all endpoints. The existing ambient
word homeomorphism transports it to the interior of every complete stopping
cell.

The three public conclusions have no caller M0, ULC, cover, retraction, or
filling hypotheses. All delta choices precede all endpoints. The existing
stablePlane metric and topology are used throughout.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualStoppingCellUniformOpenPaths

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Relative M0 at every point of a compact carrier gives uniform paths in its
specified open side. The carrier, rather than the open side, is compact. -/
private theorem compact_relativeM0_uniform_paths
    {X : Type*} [MetricSpace X] {C O : Set X}
    (hC : IsCompact C) (hOC : O ⊆ C)
    (hM0 : ∀ p ∈ C, ∀ r : ℝ, 0 < r →
      ∃ d : ℝ, 0 < d ∧
        ∀ x y : X, x ∈ O → y ∈ O →
          dist x p < d → dist y p < d →
          JoinedIn (O ∩ Metric.ball p r) x y) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ O, ∀ y ∈ O,
      dist x y < δ → JoinedIn (O ∩ Metric.ball x ε) x y := by
  classical
  intro ε hε
  have hlocal (p : ↥C) :
      ∃ d : ℝ, 0 < d ∧
        ∀ x y : X, x ∈ O → y ∈ O →
          dist x p.val < d → dist y p.val < d →
          JoinedIn (O ∩ Metric.ball p.val (ε / 2)) x y :=
    hM0 p.val p.property (ε / 2) (half_pos hε)
  choose d hd hjoin using hlocal
  have hcover : C ⊆ ⋃ p : ↥C, Metric.ball p.val (d p) := by
    intro p hp
    exact mem_iUnion.mpr
      ⟨⟨p, hp⟩, Metric.mem_ball_self (hd ⟨p, hp⟩)⟩
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric
    (c := fun p : ↥C => Metric.ball p.val (d p))
    hC (fun _ : ↥C => Metric.isOpen_ball) hcover
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨p, hp⟩ := hballs x (hOC hx)
  have hxNear : dist x p.val < d p := by
    simpa only [Metric.mem_ball] using hp (Metric.mem_ball_self hδ)
  have hyBall : y ∈ Metric.ball x δ := by
    simpa only [Metric.mem_ball, dist_comm] using hxy
  have hyNear : dist y p.val < d p := by
    simpa only [Metric.mem_ball] using hp hyBall
  have hj := hjoin p x y hx hy hxNear hyNear
  have hxTarget : dist x p.val < ε / 2 := hj.source_mem.2
  apply hj.mono
  intro z hz
  refine ⟨hz.1, ?_⟩
  change dist z x < ε
  have hzTarget : dist z p.val < ε / 2 := hz.2
  have htri := dist_triangle_right z x p.val
  linarith

/-- Uniform paths in the actual original open interior, including endpoints
arbitrarily close to its boundary. -/
theorem original_interior_uniform_small_paths :
    ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ interior (planeTranslate 0),
      ∀ y ∈ interior (planeTranslate 0),
        dist x y < δ →
          JoinedIn
            (interior (planeTranslate 0) ∩ Metric.ball x ε) x y :=
  compact_relativeM0_uniform_paths
    R148ActualSphereSides.originalPlaneTile_isCompact
    interior_subset R148OriginalInteriorM0.original_interior_M0

/-- Transport uniform open paths along an ambient homeomorphism. Uniform
continuity is obtained separately on the two compact closed carriers. -/
private theorem uniform_paths_image_of_homeomorph
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {C O : Set X} (hC : IsCompact C) (hOC : O ⊆ C)
    (hpaths : ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ O, ∀ y ∈ O, dist x y < δ →
        JoinedIn (O ∩ Metric.ball x ε) x y)
    (e : X ≃ₜ Y) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ e '' O, ∀ y ∈ e '' O, dist x y < δ →
        JoinedIn ((e '' O) ∩ Metric.ball x ε) x y := by
  intro ε hε
  have hf : UniformContinuousOn e C :=
    hC.uniformContinuousOn_of_continuous e.continuous.continuousOn
  have hg : UniformContinuousOn e.symm (e '' C) :=
    (hC.image e.continuous).uniformContinuousOn_of_continuous
      e.symm.continuous.continuousOn
  obtain ⟨η, hη, hforward⟩ :=
    (Metric.uniformContinuousOn_iff.mp hf) ε hε
  obtain ⟨ρ, hρ, hsourcePaths⟩ := hpaths η hη
  obtain ⟨δ, hδ, hinverse⟩ :=
    (Metric.uniformContinuousOn_iff.mp hg) ρ hρ
  refine ⟨δ, hδ, ?_⟩
  rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ huv
  have huC : u ∈ C := hOC hu
  have hvC : v ∈ C := hOC hv
  have hsource : dist u v < ρ := by
    simpa using hinverse (e u) (mem_image_of_mem e huC)
      (e v) (mem_image_of_mem e hvC) huv
  apply ((hsourcePaths u hu v hv hsource).map e.continuous).mono
  rintro z ⟨w, hw, rfl⟩
  exact ⟨mem_image_of_mem e hw.1,
    hforward w (hOC hw.1) u huC hw.2⟩

/-- Uniform paths in the literal interior of every complete actual stopping
cell, with all path points retained in that interior. -/
theorem originalStopping_planeCell_interior_uniform_small_paths
    (blocks : OriginalStopping.Blocks) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ interior (OriginalStopping.planeCell blocks),
      ∀ y ∈ interior (OriginalStopping.planeCell blocks),
        dist x y < δ →
          JoinedIn
            (interior (OriginalStopping.planeCell blocks) ∩
              Metric.ball x ε) x y := by
  let e := AffineCylinderInteriors.wordHomeomorph
    (OriginalStopping.word blocks)
  have hI : interior (OriginalStopping.planeCell blocks) =
      e '' interior (planeTranslate 0) := by
    rw [OriginalStopping.planeCell_eq_planeCylinder]
    exact AffineCylinderInteriors.planeCylinder_interior_eq_image
      (OriginalStopping.word blocks)
  have h := uniform_paths_image_of_homeomorph
    R148ActualSphereSides.originalPlaneTile_isCompact
    interior_subset original_interior_uniform_small_paths e
  simpa only [← hI] using h

/-- Strict uniform 0ULC in each actual stopping-cell interior. The literal
path image has diameter less than epsilon, with a uniform endpoint radius. -/
theorem originalStopping_planeCell_interior_uniform_small_diameter_paths
    (blocks : OriginalStopping.Blocks) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ interior (OriginalStopping.planeCell blocks),
      ∀ y ∈ interior (OriginalStopping.planeCell blocks),
        dist x y < δ →
          ∃ p : Path x y,
            (∀ t, p t ∈ interior (OriginalStopping.planeCell blocks)) ∧
              Metric.diam (Set.range p) < ε := by
  intro ε hε
  have hquarter : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδ, hpaths⟩ :=
    originalStopping_planeCell_interior_uniform_small_paths blocks (ε / 4) hquarter
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨p, hp⟩ := hpaths x hx y hy hxy
  refine ⟨p, (fun t => (hp t).1), ?_⟩
  have hsub : Set.range p ⊆ Metric.closedBall x (ε / 4) := by
    rintro z ⟨t, rfl⟩
    exact Metric.ball_subset_closedBall (hp t).2
  have hd := Metric.diam_le_of_subset_closedBall
    (le_of_lt hquarter) hsub
  linarith

end RauzyN4.R148ActualStoppingCellUniformOpenPaths
