import RauzyN4.BingBothStageFaceEdgeData
import RauzyN4.BingActualCubicalEdges
import RauzyN4.BingActualMacroFourFaceDisks
import RauzyN4.BingActualMacroShelling
import RauzyN4.BingFiniteFaceBoundaryRecognition

/-! Physical face-boundary recognition for the original two macro layers.
All disks, edge arcs, and finite neighbor incidences are produced internally.
The remaining input is stated literally: the actual parent frontier is
covered by its complete registered faces. No intrinsic rim is assumed. -/
noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingBothStagePhysicalFaceRims

open BingActualCubicalCells BingBothStageFaceEdgeData
open R148LiteralMacroVertexOracle R148SteppedSurfaceProjection
open R148CubicalCellSemantics R148WholeMacroFaces R148CompleteMacroContexts
open R148FaceBoundaryWitnessData

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

abbrev FacesIn (c : Context) := {f : FaceId // IsFaceAt c f}

def physicalFace (s : Stage) (f : FaceId) : Set E3 := physicalProjection '' bodyAt s f
def physicalRim (s : Stage) (f : FaceId) : Set E3 := physicalProjection '' rimAt s f
def physicalParent (s : Stage) (c : Context) : Set E3 :=
  physicalProjection '' macroCarrier (0,sourceColour c) (3+s.val)

def codeBoundary (s : Stage) (f : FaceId) : Finset Z4 :=
  let all := (squaresAt s f).flatMap edgeListOfSquare
  all.toFinset.filter fun e => all.countP (fun a => decide (a=e))=1

theorem edgesAt_incidenceOne (s : Stage) (f : FaceId) :
    (edgesAt s f).toFinset = codeBoundary s f := by
  fin_cases s
  · exact (checkedFace f).2.2
  · fin_cases f <;> decide

theorem macro_three_physicalRim (f : FaceId) :
    physicalRim 0 f = physicalProjection '' R148WholeMacroFaceBoundaries.edgeBoundary f := rfl

theorem bodyAt_subset_surface (s : Stage) (f : FaceId) : bodyAt s f ⊆ surface := by
  intro x hx
  exact macroCarrier_subset_surface (valid_zero (faceState f).1) (3+s.val) hx.1

theorem physicalFace_isPLBall (s : Stage) (f : FaceId) : IsPLBall 2 (physicalFace s f) :=
  BingActualMacroFourFaceDisks.both_stages_projected_isPLBall s f

theorem physicalParent_isPLBall (s : Stage) (c : Context) : IsPLBall 3 (physicalParent s c) := by
  fin_cases s
  · change IsPLBall 3 (physicalProjection '' macroCarrier (0,sourceColour c) 3)
    rw [macroCarrier_zero]
    exact BingActualMacroShelling.macro_three_isPLBall (sourceColour c)
  · change IsPLBall 3 (physicalProjection '' macroCarrier (0,sourceColour c) 4)
    rw [macroCarrier_zero]
    exact BingActualMacroShelling.macro_four_isPLBall (sourceColour c)

theorem physical_edge_isPLBall (s : Stage) (f : FaceId) {e : Z4} (he : e ∈ edgesAt s f) :
    IsPLBall 1 (physicalProjection '' closedCell e) := by
  have hE := BingActualCubicalEdges.closedCell_isPLBall_one e (edge_degree s f he)
  have hs : closedCell e ⊆ surface := (edge_subset_body s f he).trans (bodyAt_subset_surface s f)
  have hi : InjOn physicalProjection (closedCell e) := physicalProjection_injOn_surface.mono hs
  have hg : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  have hl := hg.mono_of_isPolyhedron hE.isPolyhedron (subset_univ (closedCell e))
  exact hE.of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hE.isPolyhedron hl hi.bijOn_image)

theorem physical_edge_subset_face (s : Stage) (f : FaceId) {e : Z4} (he : e ∈ edgesAt s f) :
    physicalProjection '' closedCell e ⊆ physicalFace s f := image_mono (edge_subset_body s f he)

theorem physicalRim_eq_edge_union (s : Stage) (f : FaceId) :
    physicalRim s f = ⋃ e ∈ (edgesAt s f).toFinset, physicalProjection '' closedCell e := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨e,List.mem_toFinset.mpr he,x,hxe,rfl⟩
  · intro hy
    obtain ⟨e,he,x,hxe,rfl⟩ := mem_iUnion₂.mp hy
    exact ⟨x,mem_iUnion₂.mpr ⟨e,List.mem_toFinset.mp he,hxe⟩,rfl⟩

theorem physical_pair_inter_subset_rim (s : Stage) (c : Context) (f g : FaceId)
    (hf : IsFaceAt c f) (hg : IsFaceAt c g) (hne : f ≠ g) :
    physicalFace s f ∩ physicalFace s g ⊆ physicalRim s f := by
  rintro y ⟨⟨x,hx,hxy⟩,⟨z,hz,hzy⟩⟩
  have he : x=z := physicalProjection_injOn_surface
    (bodyAt_subset_surface s f hx) (bodyAt_subset_surface s g hz) (hxy.trans hzy.symm)
  subst z
  exact ⟨x,pair_inter_subset_rim s c f g hf hg hne ⟨hx,hz⟩,hxy⟩

theorem physical_rim_eq_inter_other_faces (s : Stage) (c : Context) (f : FaceId)
    (hf : IsFaceAt c f) :
    physicalRim s f = physicalFace s f ∩
      ⋃ g ∈ {g | IsFaceAt c g ∧ g ≠ f}, physicalFace s g := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hh := (rim_eq_inter_other_faces s c f hf).subset hx
    obtain ⟨g,hg,hxg⟩ := mem_iUnion₂.mp hh.2
    exact ⟨⟨x,hh.1,rfl⟩,mem_iUnion₂.mpr ⟨g,hg,x,hxg,rfl⟩⟩
  · rintro ⟨hyf,hy⟩
    obtain ⟨g,⟨hg,hne⟩,hyg⟩ := mem_iUnion₂.mp hy
    exact physical_pair_inter_subset_rim s c f g hf hg hne.symm ⟨hyf,hyg⟩

theorem other_faces_subtype (s : Stage) (c : Context) (f : FacesIn c) :
    (⋃ g ∈ {g : FacesIn c | g ≠ f}, physicalFace s g.val) =
      ⋃ g ∈ {g : FaceId | IsFaceAt c g ∧ g ≠ f.val}, physicalFace s g := by
  ext x
  constructor
  · intro hx
    obtain ⟨g,hne,hxg⟩ := mem_iUnion₂.mp hx
    have hval : g.val ≠ f.val := by intro he; exact hne (Subtype.ext he)
    exact mem_iUnion₂.mpr ⟨g.val,⟨g.property,hval⟩,hxg⟩
  · intro hx
    obtain ⟨g,⟨hg,hne⟩,hxg⟩ := mem_iUnion₂.mp hx
    have hsub : (⟨g,hg⟩ : FacesIn c) ≠ f := by
      intro he
      exact hne (congrArg (fun a : FacesIn c => a.val) he)
    exact mem_iUnion₂.mpr ⟨⟨g,hg⟩,hsub,hxg⟩

/-- This is the exact still-to-be-supplied ambient cover clause. All other
geometric inputs to intrinsic face-boundary recognition have been paid above. -/
theorem image_boundary_eq_registered_rim
    (s : Stage) (c : Context)
    (hcover : frontier (physicalParent s c) = ⋃ f : FacesIn c, physicalFace s f.val)
    (f : FacesIn c) {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (physicalFace s f.val)) :
    q '' stdSimplexBoundary 2 = physicalRim s f.val := by
  have hthin : ∀ i j : FacesIn c, i ≠ j → physicalFace s i.val ∩ physicalFace s j.val ⊆
      ⋃ e ∈ (edgesAt s i.val).toFinset, physicalProjection '' closedCell e := by
    intro i j hne
    rw [← physicalRim_eq_edge_union]
    exact physical_pair_inter_subset_rim s c i.val j.val i.property j.property
      (fun h => hne (Subtype.ext h))
  have h := BingFiniteFaceBoundaryRecognition.image_boundary_eq_inter_other_faces
    (physicalParent_isPLBall s c).isPLSphere_frontier
    (fun i : FacesIn c => physicalFace s i.val)
    (fun i => physicalFace_isPLBall s i.val) hcover
    (fun i => (edgesAt s i.val).toFinset)
    (fun _ e => physicalProjection '' closedCell e)
    (fun i e he => physical_edge_isPLBall s i.val (List.mem_toFinset.mp he))
    (fun i e he => physical_edge_subset_face s i.val (List.mem_toFinset.mp he))
    hthin f hq
  rw [other_faces_subtype] at h
  exact h.trans (physical_rim_eq_inter_other_faces s c f.val f.property).symm

theorem physicalFace_isPLCellOn
    (s : Stage) (c : Context)
    (hcover : frontier (physicalParent s c) = ⋃ f : FacesIn c, physicalFace s f.val)
    (f : FacesIn c) : IsPLCellOn 2 (physicalFace s f.val) (physicalRim s f.val) := by
  obtain ⟨q,hq⟩ := physicalFace_isPLBall s f.val
  rw [← image_boundary_eq_registered_rim s c hcover f hq]
  exact isPLCellOn_id_of_isPLBall hq

end RauzyN4.BingBothStagePhysicalFaceRims
