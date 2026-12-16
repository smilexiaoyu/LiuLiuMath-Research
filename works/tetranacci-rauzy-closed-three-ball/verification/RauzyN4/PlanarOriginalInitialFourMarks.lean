import RauzyN4.PlanarOriginalSideGate
import RauzyN4.PlanarSharedInitialGrid

/-! Four actual level-27 vertices on each whole initial stopped-wall face.
The shared starting mesh and its level are independent of the target grid order. -/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarOriginalInitialFourMarks

open PlanarMesh PlanarOriginalFixedReference PlanarOriginalSideGate
open BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option maxHeartbeats 4000000

private def times (u v : ℝ) : Fin 4 → ℝ := ![0, u, v, 1]

private theorem times_in {u v : ℝ} (hu : 0 < u) (uv : u < v) (hv : v < 1)
    (a : Fin 4) : times u v a ∈ Icc (0 : ℝ) 1 := by
  fin_cases a <;> simp [times] <;> constructor <;> linarith

private theorem times_inj {u v : ℝ} (hu : 0 < u) (uv : u < v) (hv : v < 1) :
    Function.Injective (times u v) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [times] at h <;> linarith)

theorem on_initial_face (d : ℕ) (c : (T d).C) :
    ∃ w : Fin 4 → E3, Function.Injective w ∧
      (∀ a, w a ∈ (T d).rim c) ∧ ∀ a, w a ∈ (A d).vertices 27 := by
  let P := T d
  obtain ⟨z,hz⟩ :=
    (DifferentialGeometry.Topology.PiecewiseLinear.isConnected_stdSimplexBoundary 0).nonempty
  obtain ⟨i,_⟩ := mem_iUnion.mp
    ((P.X.rim c).subset (mem_image_of_mem (P.X.chart c) hz))
  let α := P.X.arc i.val
  have gr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : α x ∈ P.graph :=
    mem_iUnion.mpr ⟨i.val,(P.X.arc_pl i.val).bijOn.mapsTo hx⟩
  have rim (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : α x ∈ P.rim c := by
    rw [MeshPatch.rim,P.X.rim c]
    exact mem_iUnion.mpr ⟨i,(P.X.arc_pl i.val).bijOn.mapsTo hx⟩
  let C : PlanarOriginalSideGate.Path d 0 := {
    u := α
    cont := (P.X.arc_pl i.val).isPiecewiseAffineOn.continuousOn
    inj := (P.X.arc_pl i.val).bijOn.injOn
    graph := fun x hx => (first_graph_ports d).1 (gr x hx) }
  have old (b : Bool) : C.u (portParam b) ∈ (A d).vertices 0 :=
    (first_graph_ports d).2 ⟨i.val,b,rfl⟩
  obtain ⟨_,u,v,hu,uv,hv,_,vu,vv,_⟩ := path_gate C (old false) (old true)
  refine ⟨C.u ∘ times u v,?_,fun a => rim _ (times_in hu uv hv a),?_⟩
  · intro a b eq
    exact times_inj hu uv hv (C.inj (times_in hu uv hv a) (times_in hu uv hv b) eq)
  · intro a
    fin_cases a
    · exact (A d).vert_mono (by decide : 0 ≤ 27) (old false)
    · exact vu
    · exact vv
    · exact (A d).vert_mono (by decide : 0 ≤ 27) (old true)

def cornerMarks (d : ℕ) (c : (T d).C) := (on_initial_face d c).choose

theorem cornerMarks_injective (d : ℕ) (c : (T d).C) :
    Function.Injective (cornerMarks d c) := (on_initial_face d c).choose_spec.1

theorem cornerMarks_rim (d : ℕ) (c : (T d).C) (a : Fin 4) :
    cornerMarks d c a ∈ (T d).rim c := (on_initial_face d c).choose_spec.2.1 a

theorem cornerMarks_vertex (d : ℕ) (c : (T d).C) (a : Fin 4) :
    cornerMarks d c a ∈ (A d).vertices 27 := (on_initial_face d c).choose_spec.2.2 a

def markedPatch (d : ℕ) : MeshPatch E3 :=
  PlanarSharedInitialGrid.initialPatch (T d) (cornerMarks d)

theorem marked_graph_ports (d : ℕ) :
    (markedPatch d).graph ⊆ (A d).skeleton 27 ∧ (markedPatch d).ports ⊆ (A d).vertices 27 := by
  constructor
  · have eq : (markedPatch d).graph = (T d).graph :=
      PlanarSharedEdgeSubdivision.refine_graph _ _
    exact eq.subset.trans ((first_graph_ports d).1.trans ((A d).skel_mono (by decide : 0 ≤ 27)))
  · exact PlanarSharedInitialGrid.preserves_original_ports (T d) (cornerMarks d)
      (cornerMarks_rim d) _ ((first_graph_ports d).2.trans ((A d).vert_mono (by decide : 0 ≤ 27)))
      (cornerMarks_vertex d)

end RauzyN4.PlanarOriginalInitialFourMarks
