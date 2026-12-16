import RauzyN4.PlanarOriginalSideGate
import RauzyN4.PlanarSharedInitialGrid
import RauzyN4.PlanarTargetRectangleStep

/-! The fixed starting target of the original stopped-wall problem, with no
corner marks, parametrizations or graph/port inclusions as input. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalGridStart
open PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels PlanarOriginalSideGate
open PlanarSharedEdgeSubdivision PlanarSharedInitialGrid PlanarSharedEdgeSectors
open BingLiteralPLFrameRealization BingPhysicalColouredTileTransport R148ActualSphereCompactification
set_option autoImplicit false

theorem corners (d : ℕ) :
    ∃ w : (T d).C → Fin 4 → E3, (∀ c i, w c i∈(T d).rim c) ∧
      (∀ c, Function.Injective (w c)) ∧ ∀ c i, w c i∈(A d).vertices 27 := by
  classical
  let P := T d
  letI := P.fC
  have poly : IsPolyhedron P.carrier := IsPolyhedron.iUnion fun c =>
    (show IsPLBall 2 (P.X.disk c) from ⟨_,P.X.chart_pl c⟩).isPolyhedron
  have unit : IsPLHomeomorphOn (id : E3 → E3) (A d).carrier (A d).carrier := by
    rw [←first_carrier]; exact poly.isPLHomeomorphOn_id
  have one (c : P.C) : ∃ w : Fin 4 → E3, (∀ i, w i∈P.rim c) ∧ Function.Injective w ∧
      ∀ i,w i∈(A d).vertices 27 := by
    let t : Fin 3 → ℝ := Pi.single (0:Fin 3) (1:ℝ)
    have bt : t∈stdSimplexBoundary 2 := ⟨single_mem_stdSimplex ℝ _,2,by simp [t]⟩
    obtain ⟨i,_⟩ := mem_iUnion.mp ((P.X.rim c).subset (mem_image_of_mem (P.X.chart c) bt))
    have side : P.X.side i.val⊆P.rim c := (subset_iUnion _ i).trans (P.X.rim c).symm.subset
    obtain ⟨_,u,v,hu,uv,hv,_,fu,fv,_⟩ := actual_side_gate d 0 P id unit (first_carrier d)
      (by simpa using (first_graph_ports d).1) (by simpa using (first_graph_ports d).2) i.val
    have un : u∈Icc (0:ℝ) 1 := ⟨hu.le,uv.le.trans hv.le⟩
    have vn : v∈Icc (0:ℝ) 1 := ⟨hu.le.trans uv.le,hv.le⟩
    let b : Fin 4 → ℝ := ![0,u,v,1]
    have bounds (j : Fin 4) : b j∈Icc (0:ℝ) 1 := by
      fin_cases j <;> first | exact un | exact vn | norm_num [b]
    have inj : Function.Injective b := by
      intro x y same
      fin_cases x <;> fin_cases y <;> simp_all [b] <;> linarith
    refine ⟨P.X.arc i.val ∘ b,fun j => side ((P.X.arc_pl i.val).bijOn.mapsTo (bounds j)),
      fun x y eq => inj ((P.X.arc_pl i.val).bijOn.injOn (bounds x) (bounds y) eq),?_⟩
    intro j
    have old (k : Bool) : P.X.arc i.val (portParam k)∈(A d).vertices 27 :=
      (A d).vert_mono (Nat.zero_le _) ((first_graph_ports d).2 ⟨i.val,k,rfl⟩)
    fin_cases j
    · exact old false
    · change P.X.arc i.val u ∈ (A d).vertices 27
      simpa only [Set.image_id] using fu
    · change P.X.arc i.val v ∈ (A d).vertices 27
      simpa only [Set.image_id] using fv
    · exact old true
  choose w inR inj vertex using one
  exact ⟨w,inR,inj,vertex⟩

/-- One set of charts is fixed before choosing the precision or grid order.
All initial shared edges are subdivided together; the initial graph, ports
and all label descriptions use the calibrated level 27. -/
theorem fixed_start (d : ℕ) :
    ∃ (w : (T d).C → Fin 4 → E3) (q : (T d).C → (ℝ × ℝ) → E3),
      let P := initialPatch (T d) w
      (∀ c, IsPLHomeomorphOn (q c) BingMarkedSquareCharts.square ((T d).X.disk c)) ∧
      (∀ c, q c '' fourCorners=range (w c)) ∧ P.carrier=(A d).carrier ∧
      P.graph⊆(A d).skeleton 27 ∧ P.ports⊆(A d).vertices 27 ∧
      (∀ B∈kept d, FromCells P B) ∧
      ∀ m : ℕ, 2≤ m → ∃ G : (T d).C → SquareGrid m,
        (∀ c, PlanarGridPorts.staggered (G c) ∧ Disjoint (PlanarGridPorts.ports (q c) (G c)) P.ports) ∧
        (∀ c e, c≠e → Disjoint (PlanarGridPorts.ports (q c) (G c)) (PlanarGridPorts.ports (q e) (G e))) := by
  classical
  obtain ⟨w,rim,inj,vtx⟩ := corners d
  choose π q chart marked image using fun c : (T d).C =>
    BingMarkedSquareCharts.exists_square_chart_with_marked_corners ((T d).X.chart_pl c) (w c) (rim c) (inj c)
  let P := initialPatch (T d) w
  letI := (T d).fC
  letI := P.fI
  have finite : P.ports.Finite := (finite_range (fun z : P.I × Bool => P.X.arc z.1 (portParam z.2))).subset
    (fun _ ⟨i,b,eq⟩ => ⟨(i,b),eq.symm⟩)
  refine ⟨w,q,chart,image,first_carrier d,?_,?_,?_,?_⟩
  · rw [initialPatch,refine_graph]
    exact (first_graph_ports d).1.trans ((A d).skel_mono (Nat.zero_le _))
  · exact preserves_original_ports (T d) w rim _ ((first_graph_ports d).2.trans ((A d).vert_mono (Nat.zero_le _))) vtx
  · exact fun B h => PlanarTargetRectangleStep.refine_labels (T d) _ (initial_labels d B h)
  · intro m hm
    exact PlanarGridPorts.choose_patch_grids q (fun c => (chart c).bijOn.injOn) P.ports finite m hm

end RauzyN4.PlanarOriginalGridStart
