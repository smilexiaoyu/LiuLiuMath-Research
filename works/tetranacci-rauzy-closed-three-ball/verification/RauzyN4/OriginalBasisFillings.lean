import RauzyN4.OriginalRelationTemplates
import RauzyN4.OriginalRelationWhiskers
import RauzyN4.OriginalLoopRefinement

/-! Finite templates for all 84 actual library basis loops. The 160 original
child relations are genuine affine images, not hypotheses of nullhomotopy.
A normal subgroup of finite one-child templates is used only before taking
the contracting fixed point. Thus the recursive argument is not circular. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.GraphFilling
open Data OccurrenceData FillingData FillingChecks ParentGraphs RecursiveFill PathWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def basedRelationTemplate (s : LoopId) (r : RelationId) (hr : relationParent r=loopParent s) :
    Template boundary carriers s ((basedRelation r).map continuous_subtype_val)
      (Path.refl (ParentGraphs.base (relationParent r)).val) :=
  (fixedParentTemplate s (relationParent r) hr
    (Classical.choice (basedRelation_whisker r))).trans (whiskeredAtom s r hr)

def relationAtParent (p : ParentId) (r : RelationId) (hr : relationParent r=p) :
    Path (ParentGraphs.base p) (ParentGraphs.base p) :=
  ParentGraphs.path p true 0 0 (relationBasedWord r) (by
    have h := (relation_checked r).2.2.2.2.2.2.2.2.2.2
    simpa only [hr,graphId,ite_true] using h)

theorem relationAtParent_values (p : ParentId) (r : RelationId) (hr : relationParent r=p) (t : unitInterval) :
    (relationAtParent p r hr t : R4)=(basedRelation r t : R4) := by
  subst p
  rfl

/-- Parent transport changes only the subtype proof, not any original value. -/
theorem relation_has_template (s : LoopId) (r : RelationId) (hr : relationParent r=loopParent s) :
    HasTemplate boundary carriers s (ParentGraphs.base (loopParent s))
      (relationAtParent (loopParent s) r hr) := by
  let T := basedRelationTemplate s r hr
  have he : (ParentGraphs.base (loopParent s)).val=(ParentGraphs.base (relationParent r)).val :=
    congrArg (fun p : ParentId => (ParentGraphs.base p).val) hr.symm
  refine ⟨(T.pathCast he he).cast ?_ ?_⟩
  · apply Path.ext
    funext t
    exact (relationAtParent_values (loopParent s) r hr t).symm
  · apply Path.ext
    funext t
    exact he.symm

theorem original_relation_classes_in_templates (s : LoopId) :
    ∀ u ∈ (certificate (loopParent s)).relators,
      Relator.eval (generatorValue (loopParent s) true) u ∈
        templateSubgroup boundary carriers s (ParentGraphs.base (loopParent s)) := by
  intro u hu
  rw [(certificate_binding (loopParent s)).2] at hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  have hrp := (parent_checked (loopParent s)).2.2.2.2.2.2.2 r hr
  have ht := relation_has_template s r hrp
  have he := closed_path_label (loopParent s) true (relationBasedWord r)
    (show walkChecked (assembly (loopParent s)) 0 0 (relationBasedWord r)=true by
      have h := (relation_checked r).2.2.2.2.2.2.2.2.2.2
      simpa only [hrp] using h)
  simp only [graphId,ite_true] at he
  rw [← he]
  exact (class_mem_template_iff boundary carriers s (ParentGraphs.base (loopParent s)) _).mpr ht

theorem certified_generator_template (s : LoopId) (i : Fin (certificate (loopParent s)).rank) :
    generatorValue (loopParent s) true (i.val+1) ∈
      templateSubgroup boundary carriers s (ParentGraphs.base (loopParent s)) := by
  have h := checked_templates boundary carriers s (ParentGraphs.base (loopParent s))
    (generatorValue (loopParent s) true)
    (certificate (loopParent s)).relators
    (Relator.generators (certificate (loopParent s)).rank)
    (certificate (loopParent s)).steps (certificate (loopParent s)).checked
    (original_relation_classes_in_templates s) [(i.val+1,true)]
    (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
  simpa only [Relator.eval_singleton,ite_true] using h

theorem edgeLabels_bounded (g : GraphId) (e : EdgeSlot) : edgeLabel g e ≤ rank g :=
  ((tree_checked g).2.2.1 e).2.2.1

theorem assembly_edge_template (s : LoopId) (e : EdgeSlot) :
    edgeClass (graph (loopParent s) true) (stem (loopParent s) true) e ∈
      templateSubgroup boundary carriers s (ParentGraphs.base (loopParent s)) := by
  rw [edge_class_label]
  simp only [graphId,ite_true]
  by_cases hz : edgeLabel (assembly (loopParent s)) e=0
  · rw [hz,generatorValue_zero]
    exact Subgroup.one_mem _
  · let n := edgeLabel (assembly (loopParent s)) e
    have hp : 0<n := Nat.pos_of_ne_zero hz
    have hb : n ≤ (certificate (loopParent s)).rank := by
      rw [(certificate_binding (loopParent s)).1]
      exact edgeLabels_bounded _ e
    let i : Fin (certificate (loopParent s)).rank := ⟨n-1,by omega⟩
    have hi : i.val+1=n := by dsimp [i]; omega
    have h := certified_generator_template s i
    rwa [hi] at h

theorem assembly_word_template_class (s : LoopId) (u : EdgeWord) :
    evalWord (graph (loopParent s) true) (stem (loopParent s) true) u ∈
      templateSubgroup boundary carriers s (ParentGraphs.base (loopParent s)) := by
  induction u with
  | nil => rw [evalWord_nil]; exact Subgroup.one_mem _
  | cons a u ih =>
    rw [evalWord_cons]
    apply Subgroup.mul_mem _ _ ih
    split_ifs
    · exact assembly_edge_template s a.1
    · exact Subgroup.inv_mem _ (assembly_edge_template s a.1)

theorem refined_loop_has_template (s : LoopId) :
    HasTemplate boundary carriers s (ParentGraphs.base (loopParent s)) (refinedLoop s) := by
  apply (class_mem_template_iff boundary carriers s (ParentGraphs.base (loopParent s)) _).mp
  have h := assembly_word_template_class s (refinedLoopWord s)
  have he := PathWords.path_class (graph (loopParent s) true) (stem (loopParent s) true)
    0 0 (refinedLoopWord s) (show PathWords.checked (graph (loopParent s) true) 0 0 (refinedLoopWord s)=true by
      rw [checked_binding]
      exact (loop_checked s).2.2.2.1)
  rw [← he] at h
  change based (graph (loopParent s) true) (stem (loopParent s) true) (v:=0) (z:=0) (refinedLoop s) ∈ _ at h
  rwa [root_based_class] at h

theorem library_loop_has_template (s : LoopId) :
    HasTemplate boundary carriers s (ParentGraphs.base (loopParent s)) (libraryLoop s) :=
  HasTemplate.of_homotopic (libraryLoop_refinement s) (refined_loop_has_template s)

def originalTemplate (s : LoopId) :
    Template boundary carriers s (boundary.loop s) (Path.refl (boundary.base s)) :=
  Classical.choice (library_loop_has_template s)

/-- Actual unconditional contraction in the complete original parent carrier.
No child contraction, root disk, ANR or sphere hypothesis is supplied. -/
theorem all_84_original_basis_loop_fillings : ∀ s : LoopId,
    ∃ H : (boundary.loop s).Homotopy (Path.refl (boundary.base s)),
      ∀ x : RecursiveFill.Square,H x ∈ Parents.K (loopParent s) :=
  fill_from_finite_templates boundary carriers originalTemplate

end RauzyN4.Coloured.Common.GraphFilling
