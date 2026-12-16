import RauzyN4.PlanarOriginalFaceWords
import RauzyN4.R148EdgeStageHomeomorph
import RauzyN4.R148CertifiedPhysicalRims

/-! The initial target drawing for any subset of a registered original
body boundary. Each physical macroedge has one parameter across all
selected faces. The two levels use their actual PL disk charts. -/
noncomputable section

open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarInitialPatch

open PlanarMesh R148SteppedSurfaceProjection R148ActualWholeMacroEdges R148EdgeContactAtoms
open R148RegisteredEdgeEndpoints R148EdgeStageHomeomorph R148WholeMacroFaces R148CompleteMacroContexts
open R148FaceBoundaryWitnessData BingBothStageFaceEdgeData BingBothStagePhysicalFaceRims
open BingActualCubicalCells R148LiteralMacroVertexOracle

set_option autoImplicit false

abbrev Face (c : Context) (keep : Set FaceId) := {f : FaceId // IsFaceAt c f ∧ f ∈ keep}
def onRim (c : Context) (f : FaceId) (e : EdgeId) : Prop :=
  ∃ w ∈ PlanarRegisteredWords.word (registered c f), (row w.1).kind = e

abbrev Edge (c : Context) (keep : Set FaceId) :=
  {e : EdgeId // ∃ f : Face c keep, onRim c f.val e}

def physicalSide (l : Bool) (e : EdgeId) : Set E3 := physicalProjection '' edgeBody l e
def physicalArc (l : Bool) (e : EdgeId) : ℝ → E3 := physicalProjection ∘ param l e

theorem arc_chart (l : Bool) (e : EdgeId) :
    IsPLHomeomorphOn (physicalArc l e) (Icc 0 1) (physicalSide l e) := by
  have p := (actual_edge_isPLBall l e).isPolyhedron
  have sub : edgeBody l e ⊆ surface :=
    fun _ h => macroCarrier_subset_surface (valid_zero (colour e)) (stage l) (root_mem h)
  have aff := isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  exact (param_chart l e).trans
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn p
      (aff.mono_of_isPolyhedron p (subset_univ _))
      (physicalProjection_injOn_surface.mono sub).bijOn_image)

theorem arc_end (l : Bool) (e : EdgeId) (b : Bool) :
    physicalArc l e (portParam b) = physicalProjection (latticeVec (endZn l e b)) := by
  have h : portParam b = paramEnd b := by cases b <;> rfl
  exact congrArg physicalProjection ((congrArg (param l e) h).trans (param_end l e b))

private theorem row_at (c : Context) {f : FaceId} (hf : IsFaceAt c f) {e : EdgeId}
    (h : onRim c f e) :
    ∃ u : EdgeOccurrence, (row u).context = c ∧ (row u).kind = e := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  have hc := PlanarRegisteredWords.context_of_dart ⟨registered c f,i⟩
  have eq : PlanarRegisteredWords.flag ⟨registered c f,i⟩ = w := hi
  rw [eq,(registered_iff c f).mp hf] at hc
  exact ⟨w.1,hc,he⟩

private theorem arc_inter {c : Context} {keep : Set FaceId} (l : Bool)
    (i j : Edge c keep) (ne : i ≠ j) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (eq : physicalArc l i t = physicalArc l j s) :
    (∃ b, t = portParam b) ∧ ∃ b, s = portParam b := by
  obtain ⟨f,hf⟩ := i.property
  obtain ⟨g,hg⟩ := j.property
  obtain ⟨u,uc,ui⟩ := row_at c f.property.1 hf
  obtain ⟨v,vc,vj⟩ := row_at c g.property.1 hg
  have htx := (param_chart l i).bijOn.mapsTo ht
  have hsx := (param_chart l j).bijOn.mapsTo hs
  have e : param l i t = param l j s := physicalProjection_injOn_surface
    (macroCarrier_subset_surface (valid_zero (colour i)) (stage l) (root_mem htx))
    (macroCarrier_subset_surface (valid_zero (colour j)) (stage l) (root_mem hsx)) eq
  have h : param l i t ∈ carrier l u ∩ carrier l v := by
    change _ ∈ edgeBody l (row u).kind ∩ edgeBody l (row v).kind
    rw [ui,vj]
    exact ⟨htx,e.symm ▸ hsx⟩
  have kne : (row u).kind ≠ (row v).kind := fun h => ne (Subtype.ext (ui.symm.trans (h.trans vj)))
  obtain ⟨⟨b,eb⟩,⟨d,ed⟩⟩ :=
    (different_edges_meet_only_at_endpoints l u v (uc.trans vc.symm) kne).subset h
  have atPort (a : Bool) : portParam a = paramEnd a ∧ portParam a ∈ Icc (0 : ℝ) 1 := by
    cases a <;> norm_num [portParam,paramEnd]
  have endU : param l i (portParam b) = latticeVec (atStage l (endpoint u b)) := by
    rw [(atPort b).1,param_end,←ui,point_eq]
  have endV : param l j (portParam d) = latticeVec (atStage l (endpoint v d)) := by
    rw [(atPort d).1,param_end,←vj,point_eq]
  exact ⟨⟨b,(param_chart l i).bijOn.injOn ht (atPort b).2 (eb.trans endU.symm)⟩,
    d,(param_chart l j).bijOn.injOn hs (atPort d).2 (e.symm.trans (ed.trans endV.symm))⟩

theorem physical_rim_edges (l : Bool) (c : Context) (keep : Set FaceId) (f : Face c keep) :
    physicalRim (PlanarRegisteredWords.level l) f.val =
      ⋃ e : {e : Edge c keep // onRim c f.val e.val}, physicalSide l e.val.val := by
  have occ := (registered_iff c f.val).mp f.property.1
  have rim := PlanarRegisteredWords.whole_rim l (registered c f.val)
  rw [occ] at rim
  change physicalProjection '' rimAt _ _ = _
  rw [rim]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hx⟩ := mem_iUnion₂.mp hx
    have onR : onRim c f.val (row w.1).kind := ⟨w,hw,rfl⟩
    exact mem_iUnion.mpr ⟨⟨⟨(row w.1).kind,⟨f,onR⟩⟩,onR⟩,x,hx,rfl⟩
  · intro hy
    obtain ⟨e,x,hx,rfl⟩ := mem_iUnion.mp hy
    obtain ⟨w,hw,he⟩ := e.property
    exact ⟨x,mem_iUnion₂.mpr ⟨w,hw,show x ∈ edgeBody l (row w.1).kind from he.symm ▸ hx⟩,rfl⟩

/-- None of the finite disk or shared interval maps is supplied. -/
def patch (l : Bool) (c : Context) (keep : Set FaceId) : MeshPatch E3 := by
  classical
  let s := PlanarRegisteredWords.level l
  choose q hq using fun f : Face c keep => physicalFace_isPLBall s f.val
  let ends (i : Edge c keep) (b : Bool) := physicalProjection (latticeVec (endZn l i.val b))
  let X : FaceDrawing E3 ends (fun (f : Face c keep) (i : Edge c keep) => onRim c f.val i.val) := {
    vertex := id, vertex_inj := Function.injective_id,
    side := fun i => physicalSide l i.val, arc := fun i => physicalArc l i.val,
    arc_pl := fun i => arc_chart l i.val, port := fun i b => arc_end l i.val b,
    edge_inter := arc_inter l,
    disk := fun f => physicalFace s f.val, chart := q, chart_pl := hq,
    rim := fun f => (R148CertifiedPhysicalRims.actual_rim s c ⟨f.val,f.property.1⟩ (hq f)).trans
      (physical_rim_edges l c keep f),
    disk_inter := by
      intro i j h
      rw [R148CertifiedPhysicalRims.actual_rim s c ⟨i.val,i.property.1⟩ (hq i)]
      exact physical_pair_inter_subset_rim s c i.val j.val i.property.1 j.property.1
        (fun e => h (Subtype.ext e)) }
  exact ⟨E3,Edge c keep,Face c keep,inferInstance,inferInstance,ends,_,X,fun i => i.property⟩

theorem starting_graph (l : Bool) (c : Context) (keep : Set FaceId) :
    (patch l c keep).graph = ⋃ i : Edge c keep, physicalSide l i.val := rfl

theorem starting_ports (l : Bool) (c : Context) (keep : Set FaceId) :
    (patch l c keep).ports =
      {x | ∃ (i : Edge c keep) (b : Bool), x = physicalProjection (latticeVec (endZn l i.val b))} := by
  change {x | ∃ (i : Edge c keep) (b : Bool), x = physicalArc l i.val (portParam b)} = _
  simp only [arc_end]

end RauzyN4.PlanarInitialPatch
