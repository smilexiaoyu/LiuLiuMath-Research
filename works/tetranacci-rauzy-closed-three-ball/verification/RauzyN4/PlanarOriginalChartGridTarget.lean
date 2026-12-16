import RauzyN4.PlanarMarkedGridTarget
import RauzyN4.PlanarOriginalInitialFourMarks

/-! The fixed stopped surface has all targets with one square chart family
and one initial graph. The coordinates here are the actual fixed placement. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalChartGridTarget
open PlanarMesh PlanarOriginalFixedReference PlanarOriginalInitialFourMarks BingPhysicalColouredTileTransport
set_option autoImplicit false

/-- A direct producer for the target and start fields of the original
Reference, with exact initial patch and all old stopping-cell labels. -/
theorem original_targets (d : ℕ) :
    ∃ (n : ℕ) (q : Fin n → (ℝ×ℝ) → E3),
      (∀i,ContinuousOn ((position d) ∘ q i) squareDomain) ∧
      ∃ target : ∀m : ℕ, 2≤ m → ChartGridTarget (A d) q (kept d) m,
        (∀m (hm : 2≤ m),(target m hm).plan.stage 0=markedPatch d) ∧
        ∀m (hm : 2≤ m), ((target m hm).plan.stage 0).graph ⊆ (A d).skeleton 27 ∧
          ((target m hm).plan.stage 0).ports ⊆ (A d).vertices 27 := by
  classical
  letI := (T d).fC
  letI := Fintype.ofFinite (T d).C
  obtain ⟨q,charts,all⟩ := PlanarMarkedGridTarget.fixed_targets (T d) (A d) (kept d)
    (first_carrier d) (initial_labels d) (cornerMarks d) (cornerMarks_rim d) (cornerMarks_injective d)
  choose family same using all
  let e := (Fintype.equivFin (T d).C).symm
  let targets (m : ℕ) (hm : 2≤ m) := PlanarMarkedGridTarget.reindex (family m hm) e
  refine ⟨Fintype.card (T d).C,q ∘ e,?_,targets,?_,?_⟩
  · intro i
    exact (position d).continuous.comp_continuousOn (charts (e i)).isPiecewiseAffineOn.continuousOn
  · intro m hm
    exact same m hm
  · intro m hm
    change ((family m hm).plan.stage 0).graph ⊆ (A d).skeleton 27 ∧
      ((family m hm).plan.stage 0).ports ⊆ (A d).vertices 27
    rw [same m hm]
    exact marked_graph_ports d

end RauzyN4.PlanarOriginalChartGridTarget
