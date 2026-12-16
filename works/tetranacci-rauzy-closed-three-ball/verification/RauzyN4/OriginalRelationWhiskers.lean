import RauzyN4.OriginalChildRelations
import RauzyN4.OriginalGraphAlgebra
import RauzyN4.PathWordWhiskers

/-! A based relation is exactly a whiskered original child loop up to the
specified parent-valued homotopy. Whiskers do not change the child boundary. -/
noncomputable section
namespace RauzyN4.Coloured.Common.ParentGraphs
open Data OccurrenceData FillingData FillingChecks PathWords
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem relation_start_canonical : ∀ r : RelationId,
    stemTarget (assembly (relationParent r)) (relationStart r)=relationStart r := by decide

theorem basedRelation_whisker (r : RelationId) : (basedRelation r).Homotopic
    (((stem (relationParent r) true (relationStart r)).trans (childWordPath r)).trans
      (stem (relationParent r) true (relationStart r)).symm) := by
  let p := relationParent r
  let z := relationStart r
  have hs : walkChecked (assembly p) 0 z (stemWord (assembly p) z)=true := by
    have h := ((tree_checked (assembly p)).1 z).1
    rwa [relation_start_canonical] at h
  have hw : walkChecked (assembly p) z z (relationWord r)=true :=
    (relation_checked r).2.2.2.2.2.2.2.2.1
  obtain ⟨h,H⟩ := PathWords.whisker_loop_word (graph p true) (stem p true) 0 z
    (stemWord (assembly p) z) (relationWord r) (by rwa [checked_binding]) (by rwa [checked_binding])
  have hword := (relation_checked r).2.2.2.2.2.2.2.2.2.1
  have ha : PathWords.checked (graph p true) 0 0 (relationBasedWord r)=true := by
    rw [checked_binding]
    exact (relation_checked r).2.2.2.2.2.2.2.2.2.2
  have eqpath := PathWords.path_word_congr (graph p true) 0 0 ha h hword
  have H' : (basedRelation r).Homotopic
      (((path p true 0 z (stemWord (assembly p) z) hs).trans (childWordPath r)).trans
        (path p true 0 z (stemWord (assembly p) z) hs).symm) := by
    obtain ⟨HH⟩ := H
    exact ⟨HH.cast eqpath.symm rfl⟩
  have he : path p true 0 z (stemWord (assembly p) z) hs=stem p true z := stem_word p true z hs
  rwa [he] at H'

end RauzyN4.Coloured.Common.ParentGraphs
