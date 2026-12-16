import RauzyN4.OriginalGraphPaths

/-! Each once-chosen parent arc is homotopic, with endpoints fixed, to its
exact original affine subdivision. Every point of this homotopy remains on
that same original arc; extra intersections with other arcs are irrelevant. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.ParentGraphs
open Data OccurrenceData FillingData FillingChecks
set_option maxHeartbeats 4000000

theorem refinement_point (p : ParentId) (v : VertexId) :
    point p true (refinementVertex p v)=point p false v := by
  apply Subtype.ext
  change vertexValue p true (refinementVertex p v)=vertexValue p false v
  rw [vertexValue_eq,vertexValue_eq]
  exact congrArg Kernel.rationalPoint ((parent_checked p).2.2.2.2.1 v)

theorem library_edge_value (p : ParentId) (e : EdgeSlot) (t : I) :
    ((graph p false).edge e t:R4)=Occurrences.actualPath (origin (library p) e) t := by
  change FillingGeometry.physicalValue (edgeId (library p) e) t=_
  rw [FillingGeometry.value_binding,(parent_checked p).2.2.1]
  rfl

theorem library_edge_mem_arc (p : ParentId) (e : EdgeSlot) (t : I) :
    ((graph p false).edge e t:R4) ∈ Occurrences.actual (origin (library p) e) := by
  rw [library_edge_value]
  exact (Occurrences.actualHomeomorph (origin (library p) e) t).property

private theorem prefix3_member {A : Type*} (f : Fin 3 → A) (n : Fin 3) {a : A}
    (h : a ∈ [f 0,f 1,f 2].take (n.val+1)) : ∃ j : Fin 3,j.val ≤ n.val ∧ a=f j := by
  fin_cases n
  · have ha : a=f 0 := by simpa using h
    exact ⟨0,by decide,ha⟩
  · have ha : a=f 0 ∨ a=f 1 := by simpa using h
    rcases ha with ha|ha
    · exact ⟨0,by decide,ha⟩
    · exact ⟨1,by decide,ha⟩
  · have ha : a=f 0 ∨ a=f 1 ∨ a=f 2 := by simpa using h
    rcases ha with ha|ha|ha
    · exact ⟨0,by decide,ha⟩
    · exact ⟨1,by decide,ha⟩
    · exact ⟨2,by decide,ha⟩

theorem refinement_edge_mem_arc (p : ParentId) (e : EdgeSlot) (j : Fin 3)
    (hj : j.val ≤ (ArcData.lastIndex (physicalArc (edgeId (library p) e))).val) (t : I) :
    ((graph p true).edge (refineBranchSlot p e j) t:R4) ∈ Occurrences.actual (origin (library p) e) := by
  have href := ((parent_checked p).2.2.2.2.2.2.1 e).2.2 j hj
  have hg := (geometry_checked (library p)).1 e
  rw [(parent_checked p).2.2.1] at hg
  simp only [Bool.false_eq_true,ite_false] at hg
  let a := physicalArc (edgeId (library p) e)
  let z := FillingGeometry.arcValue (ArcData.target a j) t
  have hz : z ∈ ArcGeometry.originalArc (ArcData.target a j) :=
    (ArcGeometry.originalArcHomeomorph (ArcData.target a j) t).property
  have hs := ArcGeometry.branchSet_subset a j hj ⟨z,hz,rfl⟩
  refine ⟨branchAffine (ArcData.label a j) z,?_,?_⟩
  · simpa only [a,hg.2.1] using hs
  · change proj (shift (origin (library p) e))+branchAffine (ArcData.label a j) z=
      FillingGeometry.physicalValue (edgeId (assembly p) (refineBranchSlot p e j)) t
    simp only [FillingGeometry.physicalValue,href.1,href.2.1,href.2.2,ite_true,proj_add,branchAffine]
    rw [hg.2.2.1,add_assoc]

def refinedEdgeRaw (p : ParentId) (e : EdgeSlot) :
    Path (point p true (refinementVertex p (source (library p) e)))
      (point p true (refinementVertex p (target (library p) e))) :=
  path p true _ _ (refineWord p e) ((parent_checked p).2.2.2.2.2.2.1 e).1

def refinedEdge (p : ParentId) (e : EdgeSlot) :
    Path (point p false (source (library p) e)) (point p false (target (library p) e)) :=
  (refinedEdgeRaw p e).cast (refinement_point p _).symm (refinement_point p _).symm

theorem refinedEdge_mem_arc (p : ParentId) (e : EdgeSlot) (t : I) :
    (refinedEdge p e t:R4) ∈ Occurrences.actual (origin (library p) e) := by
  apply PathWords.path_mem (graph p true)
    (refinementVertex p (source (library p) e)) (refinementVertex p (target (library p) e)) (refineWord p e)
    (show PathWords.checked (graph p true) (refinementVertex p (source (library p) e))
      (refinementVertex p (target (library p) e)) (refineWord p e)=true by
        rw [checked_binding]; exact ((parent_checked p).2.2.2.2.2.2.1 e).1)
    (A := {x : Carrier p | x.val ∈ Occurrences.actual (origin (library p) e)})
  · have hv := library_edge_mem_arc p e 0
    rw [Path.source] at hv
    change (point p true (refinementVertex p (source (library p) e)):R4) ∈ Occurrences.actual (origin (library p) e)
    rwa [refinement_point]
  · intro a ha u
    rw [((parent_checked p).2.2.2.2.2.2.1 e).2.1] at ha
    obtain ⟨j,hj,haj⟩ := prefix3_member
      (fun j : Fin 3 => (refineBranchSlot p e j,!ArcData.reverse (physicalArc (edgeId (library p) e)) j)) _ ha
    rw [haj]
    exact refinement_edge_mem_arc p e j hj u

/-- Homotopy in the original parent subtype, derived from the original arc
homeomorphism and no approximation to an abstract edge. -/
theorem parent_edge_refinement (p : ParentId) (e : EdgeSlot) :
    ((graph p false).edge e).Homotopic (refinedEdge p e) := by
  let A := Occurrences.actual (origin (library p) e)
  have hp := library_edge_mem_arc p e
  have hq := refinedEdge_mem_arc p e
  have ha : (point p false (source (library p) e):R4) ∈ A := by
    have hh := hp 0
    have he : (graph p false).edge e 0=point p false (source (library p) e) := Path.source _
    rw [he] at hh
    exact hh
  have hb : (point p false (target (library p) e):R4) ∈ A := by
    have hh := hp 1
    have he : (graph p false).edge e 1=point p false (target (library p) e) := Path.target _
    rw [he] at hh
    exact hh
  obtain ⟨H,hH⟩ := Occurrences.occurrence_ambient_homotopy (origin (library p) e) ha hb
    (((graph p false).edge e).map continuous_subtype_val) ((refinedEdge p e).map continuous_subtype_val) hp hq
  have hpar : parent (origin (library p) e)=p := by
    have h := (geometry_checked (library p)).1 e
    rw [(parent_checked p).2.2.1] at h
    exact h.2.2.2.trans (parent_checked p).1
  have hmem (x : I × I) : H x ∈ Carrier p := by
    have hm := (hH x.1 x.2).2
    rwa [hpar] at hm
  let H' : ((graph p false).edge e).Homotopy (refinedEdge p e) := {
    toFun := fun x => ⟨H x,hmem x⟩
    continuous_toFun := H.continuous.subtype_mk hmem
    map_zero_left := fun t => Subtype.ext (H.apply_zero t)
    map_one_left := fun t => Subtype.ext (H.apply_one t)
    prop' := by
      intro t u hu
      apply Subtype.ext
      change H (t,u)=(((graph p false).edge e).map continuous_subtype_val) u
      exact H.prop' t u hu }
  exact ⟨H'⟩

end RauzyN4.Coloured.Common.ParentGraphs
