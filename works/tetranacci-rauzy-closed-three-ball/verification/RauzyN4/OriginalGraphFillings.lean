import RauzyN4.OriginalBasisFillings

/-! The finite one-child templates have now been evaluated at the SAME
contracting fixed point. This proves actual original-valued contractions,
not merely membership in the algebraic subgroup of template recipes. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.GraphFilling
open Data OccurrenceData FillingData FillingChecks ParentGraphs RecursiveFill PathWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

abbrev fixedSquares : RecursiveFill.Space boundary :=
  RecursiveFill.fixed boundary (templateOperator boundary carriers originalTemplate)

theorem fixedSquares_mem (s : LoopId) (x : RecursiveFill.Square) :
    fixedSquares.val s x ∈ Parents.K (loopParent s) :=
  RecursiveFill.fixed_mem boundary (templateOperator boundary carriers originalTemplate)
    (templateCarriers boundary carriers originalTemplate) s x

theorem template_run_original {s : LoopId} {a b : R4} {p q : Path a b}
    (T : Template boundary carriers s p q) (x : RecursiveFill.Square) :
    T.run fixedSquares x ∈ Parents.K (loopParent s) := by
  rcases T.rule x with ⟨v,hv,he⟩|⟨t,l,y,hl,he⟩
  · have h : T.run fixedSquares x=v := he fixedSquares
    rw [h]
    exact hv
  · have h : T.run fixedSquares x=branchAffine l (fixedSquares.val t y) := he fixedSquares
    rw [h]
    exact carriers.child_subset s t l hl ⟨fixedSquares.val t y,fixedSquares_mem t y,rfl⟩

def liftCarrierHomotopy {p : ParentId} {a b : Carrier p} {u v : Path a b}
    (H : (u.map continuous_subtype_val).Homotopy (v.map continuous_subtype_val))
    (hH : ∀ x : RecursiveFill.Square,H x ∈ Carrier p) : u.Homotopy v where
  toFun x := ⟨H x,hH x⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (H.apply_zero t)
  map_one_left t := Subtype.ext (H.apply_one t)
  prop' t x hx := Subtype.ext (H.prop' t x hx)

theorem has_template_actual_null (s : LoopId)
    (p : Path (ParentGraphs.base (loopParent s)) (ParentGraphs.base (loopParent s)))
    (h : HasTemplate boundary carriers s (ParentGraphs.base (loopParent s)) p) :
    p.Homotopic (Path.refl (ParentGraphs.base (loopParent s))) := by
  obtain ⟨T⟩ := h
  have he : (Path.refl (ParentGraphs.base (loopParent s))).map continuous_subtype_val=
      Path.refl (ParentGraphs.base (loopParent s)).val := by ext t; rfl
  let H := (T.run fixedSquares).cast rfl he.symm
  exact ⟨liftCarrierHomotopy H (fun x => template_run_original T x)⟩

def basisContraction (s : LoopId) : (libraryLoop s).Homotopy (Path.refl (ParentGraphs.base (loopParent s))) :=
  Classical.choice (has_template_actual_null s (libraryLoop s) (library_loop_has_template s))

theorem template_class_trivial (s : LoopId) {g : LoopClass (ParentGraphs.base (loopParent s))}
    (hg : g ∈ templateSubgroup boundary carriers s (ParentGraphs.base (loopParent s))) : g=1 := by
  obtain ⟨p,hp,hT⟩ := hg
  rw [← hp]
  exact classOf_eq_iff.mpr (has_template_actual_null s p hT)

theorem every_parent_has_basis : ∀ p : ParentId,∃ s : LoopId,loopParent s=p := by decide

theorem assembly_edge_trivial (p : ParentId) (e : EdgeSlot) :
    edgeClass (graph p true) (stem p true) e=1 := by
  obtain ⟨s,rfl⟩ := every_parent_has_basis p
  exact template_class_trivial s (assembly_edge_template s e)

theorem library_basis_class (p : ParentId) (i : Fin 13)
    (h : walkChecked (library p) 0 0 (basisWord (library p) i)=true) :
    classOf (ParentGraphs.path p false 0 0 (basisWord (library p) i) h)=generatorValue p false (i.val+1) := by
  have hw := ((tree_checked (library p)).2.2.2 i).2
  have he : walkChecked (library p) 0 0 (edgeLoopWord (library p) (generatorSlot (library p) i))=true := by
    rwa [← hw]
  have hp := PathWords.path_word_congr (graph p false) 0 0
    (show PathWords.checked (graph p false) 0 0 (basisWord (library p) i)=true by rwa [checked_binding])
    (show PathWords.checked (graph p false) 0 0 (edgeLoopWord (library p) (generatorSlot (library p) i))=true by rwa [checked_binding]) hw
  calc
    _=classOf (ParentGraphs.path p false 0 0 (edgeLoopWord (library p) (generatorSlot (library p) i)) he) := congrArg classOf hp
    _=edgeClass (graph p false) (stem p false) (generatorSlot (library p) i) := edge_loop_class p false _ he
    _=generatorValue p false (i.val+1) := (generatorValue_succ p false i).symm

theorem library_generator_trivial (p : ParentId) (i : Fin 13) (hi : i.val < rank (library p)) :
    generatorValue p false (i.val+1)=1 := by
  obtain ⟨s,hp,hk⟩ := library_basis_complete p i hi
  subst p
  subst i
  have hc := ((tree_checked (library (loopParent s))).2.2.2 (loopIndex s)).1
  have hw := (loop_checked s).1
  have hp := PathWords.path_word_congr (graph (loopParent s) false) 0 0
    (show PathWords.checked (graph (loopParent s) false) 0 0 (loopWord s)=true by
      rw [checked_binding]; exact (loop_checked s).2.2.1)
    (show PathWords.checked (graph (loopParent s) false) 0 0 (basisWord (library (loopParent s)) (loopIndex s))=true by rwa [checked_binding]) hw
  have he : classOf (libraryLoop s)=generatorValue (loopParent s) false ((loopIndex s).val+1) :=
    (congrArg classOf hp).trans (library_basis_class (loopParent s) (loopIndex s) hc)
  rw [← he]
  exact classOf_eq_iff.mpr ⟨basisContraction s⟩

theorem library_edge_trivial (p : ParentId) (e : EdgeSlot) :
    edgeClass (graph p false) (stem p false) e=1 := by
  by_cases hz : edgeLabel (library p) e=0
  · exact zero_edge_class p false e hz
  · have hh := ((tree_checked (library p)).2.2.1 e).2.2.2
    rw [if_neg hz] at hh
    obtain ⟨i,hi,hs⟩ := hh
    have hlt : i.val < rank (library p) := by
      have hb := edgeLabels_bounded (library p) e
      omega
    rw [← hs]
    exact (generatorValue_succ p false i).symm.trans (library_generator_trivial p i hlt)

theorem all_edge_classes_trivial (p : ParentId) (b : Bool) (e : EdgeSlot) :
    edgeClass (graph p b) (stem p b) e=1 := by
  cases b
  · exact library_edge_trivial p e
  · exact assembly_edge_trivial p e

theorem all_word_classes_trivial (p : ParentId) (b : Bool) (u : EdgeWord) :
    evalWord (graph p b) (stem p b) u=1 := by
  induction u with
  | nil => exact evalWord_nil _ _
  | cons a u ih =>
    rw [evalWord_cons,all_edge_classes_trivial,ih]
    simp

/-- Every checked closed word, at any vertex, in any of the 38 parent or
38 complete assembly graphs contracts in its actual original parent. -/
theorem every_original_graph_word_contracts (p : ParentId) (b : Bool) (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId p b) v v u=true) :
    (ParentGraphs.path p b v v u h).Homotopic (Path.refl (point p b v)) := by
  apply based_injective (graph p b) (stem p b) (v:=v) (z:=v)
  rw [based_refl]
  change based (graph p b) (stem p b) (v:=v) (z:=v) (PathWords.path (graph p b) v v u _) = 1
  rw [path_class]
  exact all_word_classes_trivial p b u

/-- Every finite path word is homotopic to any other with the same endpoints
in that graph, while retaining its original carrier and endpoint parameters. -/
theorem original_graph_paths_same_endpoints (p : ParentId) (b : Bool) (v z : VertexId) (u w : EdgeWord)
    (hu : walkChecked (graphId p b) v z u=true) (hw : walkChecked (graphId p b) v z w=true) :
    (ParentGraphs.path p b v z u hu).Homotopic (ParentGraphs.path p b v z w hw) := by
  apply based_injective (graph p b) (stem p b) (v:=v) (z:=z)
  change based (graph p b) (stem p b) (v:=v) (z:=z) (PathWords.path (graph p b) v z u _)=
    based (graph p b) (stem p b) (v:=v) (z:=z) (PathWords.path (graph p b) v z w _)
  rw [path_class,path_class,all_word_classes_trivial,all_word_classes_trivial]

end RauzyN4.Coloured.Common.GraphFilling
