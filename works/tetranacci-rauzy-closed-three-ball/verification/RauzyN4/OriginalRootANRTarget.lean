import RauzyN4.MetricANRCriterion
import RauzyN4.OriginalRootLC1Final
import RauzyN4.StableChart

/-! Exact ANR obligation for the unchanged original root in its actual
three-dimensional stable-plane chart. This is a proved equivalence between
the universal metric ANR target and ONE concrete open-neighborhood retraction.
It does not claim that the remaining retraction has already been constructed. -/
noncomputable section
open Set Topology
namespace RauzyN4.ANR
universe u
set_option maxHeartbeats 2000000
abbrev StableCoordinates := Fin 3 → ℝ

def rootCoordinates (r : Fin 12) : C(rootContact r,StableCoordinates) where
  toFun x := stableChart ⟨x.val,originalTile_subset_plane x.property.1⟩
  continuous_toFun := stableChart.continuous.comp (continuous_subtype_val.subtype_mk _)

theorem rootCoordinates_injective (r : Fin 12) : Function.Injective (rootCoordinates r) := by
  intro x y h
  have he := stableChart.injective h
  exact Subtype.ext (congrArg (fun z : stablePlane => z.val) he)

theorem rootCoordinates_closedEmbedding (r : Fin 12) : IsClosedEmbedding (rootCoordinates r) := by
  letI : CompactSpace (rootContact r) := isCompact_iff_compactSpace.mp (rootContact_isCompact r)
  exact (rootCoordinates r).continuous.isClosedEmbedding (rootCoordinates_injective r)

/-- No abstract ANR-recognition theorem is assumed. Once the displayed
geometric retraction is supplied, all metric ambient embeddings follow by the
proved Tietze construction. The statement also goes in the reverse direction. -/
theorem original_root_ANR_iff_three_space_retraction (r : Fin 12) :
    MetricANR.{0,0} (rootContact r) ↔
      ∃ O : Set StableCoordinates,IsOpen O ∧
        ∃ (hO : ∀ x : rootContact r,rootCoordinates r x ∈ O) (q : C(O,rootContact r)),
          ∀ x : rootContact r,q ⟨rootCoordinates r x,hO x⟩=x :=
  closedEmbedding_ANR_iff_neighborhoodRetraction (rootCoordinates r) (rootCoordinates_closedEmbedding r)

/-- The extension target quantifies over arbitrary closed subsets of every
metric source, not merely a two-dimensional skeleton or the original ambient. -/
theorem original_root_metricANE_iff_ANR (r : Fin 12) :
    MetricANE.{0,0} (rootContact r) ↔ MetricANR.{0,0} (rootContact r) :=
  closedEmbedding_metricANE_iff_ANR (rootCoordinates r) (rootCoordinates_closedEmbedding r)

/-- All-source-universe version of the forward construction. -/
theorem original_root_retraction_yields_extensions (r : Fin 12)
    (h : NeighborhoodRetraction (rootCoordinates r)) : MetricANE.{0,u} (rootContact r) :=
  neighborhoodRetraction_implies_metricANE (rootCoordinates r) h

theorem original_root_retraction_yields_ANR (r : Fin 12)
    (h : NeighborhoodRetraction (rootCoordinates r)) : MetricANR.{0,u} (rootContact r) :=
  metricANE_implies_ANR (original_root_retraction_yields_extensions r h)

end RauzyN4.ANR
