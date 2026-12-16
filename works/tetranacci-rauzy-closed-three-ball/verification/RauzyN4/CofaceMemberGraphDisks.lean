import RauzyN4.CofaceCarrierTable

/-! Every continuous loop in every original MEMBER graph, and every COMPLETE
child graph of a positive coface, has its actual disk in the designated
coface carrier. This does not conflate member graphs with their union. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces
open Data OccurrenceData ParentData ContinuousGraphs
set_option maxHeartbeats 3000000

def translatedGraphDisk (c : Cell) (b : Bool) {x : Model c.1 b} (q : Path x x) :
    C(PathDisk.Disk,R4) :=
  (⟨fun y : ParentGraphs.Carrier c.1 => proj c.2+y.val,
    continuous_const.add continuous_subtype_val⟩ : C(ParentGraphs.Carrier c.1,R4)).comp
      (originalContinuousGraphDisk c.1 b q)

theorem translatedGraphDisk_mem (c : Cell) (b : Bool) {x : Model c.1 b}
    (q : Path x x) (z : PathDisk.Disk) : translatedGraphDisk c b q z ∈ placed c := by
  exact ⟨originalContinuousGraphDisk c.1 b q z,(originalContinuousGraphDisk c.1 b q z).property,rfl⟩

theorem translatedGraphDisk_parameter (c : Cell) (b : Bool) {x : Model c.1 b}
    (q : Path x x) (t : unitInterval) :
    translatedGraphDisk c b q (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
      proj c.2+(ContinuousGraphs.realization c.1 b (q t):R4) := by
  change proj c.2+(originalContinuousGraphDisk c.1 b q _).val=_
  rw [originalContinuousGraphDisk_parameter]

/-- All 4059 parent occurrences are handled by one proved transport theorem,
without choosing a polygonal loop or assuming an original graph embedding. -/
theorem Row.member_graph_loop_disk (R : Row) (c : Cell) (hc : c ∈ R.members)
    (b : Bool) {x : Model c.1 b} (q : Path x x) :
    ∃ F : C(PathDisk.Disk,R4),(∀ z,F z ∈ carrier R.members) ∧
      ∀ t : unitInterval,F (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
        proj c.2+(ContinuousGraphs.realization c.1 b (q t):R4) := by
  refine ⟨translatedGraphDisk c b q,?_,translatedGraphDisk_parameter c b q⟩
  exact fun z => mem_iUnion₂.mpr ⟨c,hc,translatedGraphDisk_mem c b q z⟩

/-- Every point of every child disk stays in the original coface carrier.
This applies to children which do NOT contain the selected common point. -/
theorem Row.child_graph_loop_disk (R : Row) (c : Cell) (hc : c ∈ R.expanded)
    (b : Bool) {x : Model c.1 b} (q : Path x x) :
    ∃ F : C(PathDisk.Disk,R4),(∀ z,F z ∈ carrier R.members) ∧
      ∀ t : unitInterval,F (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
        H (proj c.2+(ContinuousGraphs.realization c.1 b (q t):R4)) := by
  let Hmap : C(R4,R4) := ⟨H,continuous_H⟩
  refine ⟨Hmap.comp (translatedGraphDisk c b q),?_,?_⟩
  · intro z
    exact R.every_child_in_original_carrier c hc ⟨_,translatedGraphDisk_mem c b q z,rfl⟩
  · intro t
    change H (translatedGraphDisk c b q _)=_
    rw [translatedGraphDisk_parameter]

/-- Equal child keys retain every original parent occurrence and branch. -/
theorem Row.child_origins_preserved (R : Row) (c : Cell) :
    c ∈ R.expanded ↔ ∃ d ∈ R.members,∃ j : Fin 5,child d j=c := by
  have he := congrArg (fun S : Finset Cell => c ∈ S) R.expansion
  have hm : c ∈ R.expanded ↔ c ∈ children R.members := by
    simpa only [List.mem_toFinset] using Iff.of_eq he
  rw [hm]
  simp [children,List.mem_flatMap,List.mem_map]

end RauzyN4.Coloured.Common.Cofaces
