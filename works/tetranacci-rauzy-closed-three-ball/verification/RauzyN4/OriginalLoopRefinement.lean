import RauzyN4.OriginalArcRefinement
import RauzyN4.PathWordSubstitution

/-! The complete original parent library loop is homotopic to its once-fixed
assembly expansion. All parameters/endpoints and original carriers agree;
no inverse to the physical graph realization is invoked. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.ParentGraphs
open Data OccurrenceData FillingData FillingChecks
set_option maxHeartbeats 4000000

def refinementReplacement (p : ParentId) :
    PathWords.Replacement (graph p false) (graph p true) where
  vertex := refinementVertex p
  point_eq v := (refinement_point p v).symm
  word := refineWord p
  check e := by
    rw [checked_binding]
    exact ((parent_checked p).2.2.2.2.2.2.1 e).1
  homotopy := parent_edge_refinement p

theorem refinement_expansion (p : ParentId) (w : EdgeWord) :
    (refinementReplacement p).expand (graph p false) (graph p true) w=refinement p w := rfl

/-- Actual original-value homotopy of all 84 parent basis loops to their
full checked child-assembly words. -/
theorem libraryLoop_refinement (s : LoopId) : (libraryLoop s).Homotopic (refinedLoop s) := by
  let p := loopParent s
  have hc : PathWords.checked (graph p false) 0 0 (loopWord s)=true := by
    rw [checked_binding]
    exact (loop_checked s).2.2.1
  have H := (refinementReplacement p).path_homotopy (graph p false) (graph p true) (stem p true)
    0 0 (loopWord s) hc
  have hv : refinementVertex p 0=0 := (parent_checked p).2.2.2.2.2.1
  have hw : (refinementReplacement p).expand (graph p false) (graph p true) (loopWord s)=refinedLoopWord s :=
    (refinement_expansion p _).trans (loop_checked s).2.2.2.2.symm
  have hend : point p true (refinementVertex p 0)=base p := by rw [hv]; rfl
  have he :
      ((PathWords.path (graph p true) (refinementVertex p 0) (refinementVertex p 0)
        ((refinementReplacement p).expand (graph p false) (graph p true) (loopWord s))
        ((refinementReplacement p).expand_checked (graph p false) (graph p true) 0 0 (loopWord s) hc)).cast
        (refinement_point p 0).symm (refinement_point p 0).symm)=refinedLoop s := by
    apply Path.ext
    funext t
    have hz : PathWords.checked (graph p true) (refinementVertex p 0) (refinementVertex p 0) (refinedLoopWord s)=true := by
      rw [hv,checked_binding]
      exact (loop_checked s).2.2.2.1
    have hh := PathWords.path_word_congr (graph p true) (refinementVertex p 0) (refinementVertex p 0)
      ((refinementReplacement p).expand_checked (graph p false) (graph p true) 0 0 (loopWord s) hc) hz hw
    have hval := congrArg (fun q => q t) hh
    have endpointValues (v z v' z' : VertexId) (hv' : v=v') (hz' : z=z')
        (h1 : PathWords.checked (graph p true) v z (refinedLoopWord s)=true)
        (h2 : PathWords.checked (graph p true) v' z' (refinedLoopWord s)=true) :
        PathWords.path (graph p true) v z (refinedLoopWord s) h1 t=
        PathWords.path (graph p true) v' z' (refinedLoopWord s) h2 t := by
      subst v'
      subst z'
      rfl
    have h0 : PathWords.checked (graph p true) 0 0 (refinedLoopWord s)=true := by
      rw [checked_binding]
      exact (loop_checked s).2.2.2.1
    exact hval.trans (endpointValues _ _ 0 0 hv hv hz h0)


  obtain ⟨H'⟩ := H
  exact ⟨H'.cast rfl he⟩

end RauzyN4.Coloured.Common.ParentGraphs
