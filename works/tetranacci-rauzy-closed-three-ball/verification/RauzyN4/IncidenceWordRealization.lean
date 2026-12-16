import RauzyN4.IncidenceOriginalWords

/-! The constructed forward realization transports original edge words with
all orientations and endpoints. Combining unsplitting and edge reparametrization
connects every continuous abstract graph path to a checked original word. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph.Incidence
set_option maxHeartbeats 4000000
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [TopologicalSpace X]
variable [Fintype V] [Fintype E] (D : PathWords.Graph V E X)

def realizedGraph : PathWords.Graph V E X where
  point := D.point
  source := D.source
  target := D.target
  edge := realizedEdge D

theorem abstract_checker (a b : V) (w : PathWords.Word E) :
    PathWords.checked (abstractGraph D) a b w=PathWords.checked D a b w :=
  PathWords.checker_ext (abstractGraph D) D (fun _ => rfl) (fun _ => rfl) a b w

theorem realized_checker (a b : V) (w : PathWords.Word E) :
    PathWords.checked (realizedGraph D) a b w=PathWords.checked D a b w :=
  PathWords.checker_ext (realizedGraph D) D (fun _ => rfl) (fun _ => rfl) a b w

theorem originalCheck {a b : V} {w : PathWords.Word E}
    (h : PathWords.checked (abstractGraph D) a b w=true) : PathWords.checked D a b w=true := by
  rwa [abstract_checker] at h

theorem realizedCheck {a b : V} {w : PathWords.Word E}
    (h : PathWords.checked (abstractGraph D) a b w=true) : PathWords.checked (realizedGraph D) a b w=true := by
  rw [realized_checker]
  exact originalCheck D h

def edgeReplacement : PathWords.Replacement (realizedGraph D) D where
  vertex := id
  point_eq _ := rfl
  word e := [(e,true)]
  check e := by simp [PathWords.checked,PathWords.valid,PathWords.finish,PathWords.start,PathWords.stop,realizedGraph]
  homotopy e := by
    change (realizedEdge D e).Homotopic ((D.edge e).trans (Path.refl (D.point (D.target e))))
    exact (realizedEdge_homotopic D e).trans (Path.Homotopic.trans_refl (D.edge e)).symm

theorem edgeReplacement_expand (w : PathWords.Word E) : (edgeReplacement D).expand (realizedGraph D) D w=w := by
  have hletter (a : PathWords.Letter E) : (edgeReplacement D).signedWord (realizedGraph D) D a=[a] := by
    rcases a with ⟨e,b⟩
    cases b <;> rfl
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (edgeReplacement D).signedWord (realizedGraph D) D a++(edgeReplacement D).expand (realizedGraph D) D w=a::w
    rw [hletter,ih]
    rfl

def mapAtVertices {a b : V} (p : Path (vertexNode D a) (vertexNode D b)) : Path (D.point a) (D.point b) :=
  (p.map (forward D).continuous).cast (forward_vertex D a).symm (forward_vertex D b).symm

theorem map_checked_word (a b : V) (w : PathWords.Word E)
    (h : PathWords.checked (abstractGraph D) a b w=true) :
    mapAtVertices D (PathWords.path (abstractGraph D) a b w h)=
      PathWords.path (realizedGraph D) a b w (realizedCheck D h) := by
  apply Path.ext
  funext t
  have hm : PathWords.checked (realizedGraph D) a b (w.map (fun k : PathWords.Letter E => (k.1,k.2)))=true := by
    simpa using realizedCheck D h
  have hv := PathWords.path_values_map (abstractGraph D) (realizedGraph D) (fun e => e) (forward D)
    (fun e u => rfl) a b a b w h hm (forward_vertex D a).symm t
  change forward D ((PathWords.path (abstractGraph D) a b w h) t)=(PathWords.path (realizedGraph D) a b w (realizedCheck D h)) t
  simpa using hv.symm


theorem original_word_homotopy (a b : V) (w : PathWords.Word E)
    (h : PathWords.checked (abstractGraph D) a b w=true) :
    (mapAtVertices D (PathWords.path (abstractGraph D) a b w h)).Homotopic (PathWords.path D a b w (originalCheck D h)) := by
  rw [map_checked_word]
  have hh := (edgeReplacement D).path_homotopy_intrinsic (realizedGraph D) D a b w (realizedCheck D h)
  have he := PathWords.path_word_congr D a b
    ((edgeReplacement D).expand_checked (realizedGraph D) D a b w (realizedCheck D h)) (originalCheck D h) (edgeReplacement_expand D w)
  change (PathWords.path (realizedGraph D) a b w (realizedCheck D h)).Homotopic
    (PathWords.path D a b ((edgeReplacement D).expand (realizedGraph D) D w)
      ((edgeReplacement D).expand_checked (realizedGraph D) D a b w (realizedCheck D h))) at hh
  rwa [he] at hh

/-- The output word is in the original E labels, not the private subdivision
edges. No path in the original image is assumed to possess an abstract lift. -/
theorem continuous_forward_path_original_word (a b : V)
    (p : Path (vertexNode D a) (vertexNode D b)) :
    ∃ u : PathWords.Word E,∃ hu : PathWords.checked D a b u=true,
      (mapAtVertices D p).Homotopic (PathWords.path D a b u hu) := by
  obtain ⟨u,hu,hp⟩ := continuous_path_original_edge_word D a b p
  have hm := PathWords.homotopic_cast (hp.map (forward D)) (forward_vertex D a).symm (forward_vertex D b).symm
  exact ⟨u,originalCheck D hu,hm.trans (original_word_homotopy D a b u hu)⟩

theorem continuous_forward_vertex_loop_null (a : V)
    (hwords : ∀ w : PathWords.Word E,∀ hw : PathWords.checked D a a w=true,
      (PathWords.path D a a w hw).Homotopic (Path.refl (D.point a)))
    (p : Path (vertexNode D a) (vertexNode D a)) :
    (mapAtVertices D p).Homotopic (Path.refl (D.point a)) := by
  obtain ⟨u,hu,hp⟩ := continuous_forward_path_original_word D a a p
  exact hp.trans (hwords u hu)

end RauzyN4.AbstractGraph.Incidence
