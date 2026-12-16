import RauzyN4.R148CertifiedPhysicalRims
import RauzyN4.R148EdgeStageHomeomorph
import RauzyN4.R148EqualDepthMacroTranslation
import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary

/-! Individual intrinsic cells of the two literal macro layers.  The maps
in this file are constructed from the actual cubical balls, actual shared
faces, and whole monotone edges.  No cell or chart is a premise.  Recognition
of an arbitrary global label row as one of these translated occurrences is
kept separate from these geometric constructions. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualIntrinsicCellInstances

open BingActualCubicalCells BingBothStageFaceEdgeData BingBothStagePhysicalFaceRims
open R148LiteralMacroVertexOracle R148SteppedSurfaceProjection
open R148ActualWholeMacroEdges R148RegisteredEdgeEndpoints R148EdgeStageHomeomorph
open R148CompleteMacroContexts R148EqualDepthMacroTranslation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- A point has its actual empty intrinsic boundary. -/
theorem singleton_cell (x : E3) : IsPLCellOn 0 ({x} : Set E3) ∅ := by
  let q : (Fin 1 → ℝ) → E3 := fun _ => x
  have hp := (isHPolytope_stdSimplex (Fin 1)).isPolyhedron
  have ha : IsPiecewiseAffineOn q (univ : Set (Fin 1 → ℝ)) :=
    isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (Fin 1 → ℝ) x) isOpen_univ
  have hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 1)) {x} := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp
      (ha.mono_of_isPolyhedron hp (subset_univ _))
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro a ha b hb _
      have ea : a = fun _ : Fin 1 => (1 : ℝ) := by
        simpa only [stdSimplex_unique, mem_singleton_iff] using ha
      have eb : b = fun _ : Fin 1 => (1 : ℝ) := by
        simpa only [stdSimplex_unique, mem_singleton_iff] using hb
      exact ea.trans eb.symm
    · rintro y rfl
      exact ⟨fun _ => 1, by rw [stdSimplex_unique]; rfl, rfl⟩
  simpa only [stdSimplexBoundary_zero, image_empty] using
    isPLCellOn_id_of_isPLBall hq

/-- The exact four-or-more-body registered intersection is the point cell. -/
theorem actual_vertex_cell (l : Bool) (v : VertexOccurrence) :
    IsPLCellOn 0 (physicalProjection '' fullVertex l v) ∅ := by
  rw [whole_vertex_eq_point, image_singleton]
  exact singleton_cell _

private theorem simplex_interval_chart :
    IsPLHomeomorphOn (fun x : Fin 2 → ℝ => x 1)
      (stdSimplex ℝ (Fin 2)) (Icc (0 : ℝ) 1) := by
  have hp := (isHPolytope_stdSimplex (Fin 2)).isPolyhedron
  have ha : IsPiecewiseAffineOn (fun x : Fin 2 → ℝ => x 1) univ :=
    isPiecewiseAffineOn_of_affine
      (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap isOpen_univ
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp
    (ha.mono_of_isPolyhedron hp (subset_univ _))
  refine ⟨fun _ hx => mem_Icc_of_mem_stdSimplex hx 1, ?_, ?_⟩
  · intro x hx y hy he
    change x 1 = y 1 at he
    have ex : x 0 + x 1 = 1 := by simpa only [Fin.sum_univ_two] using hx.2
    have ey : y 0 + y 1 = 1 := by simpa only [Fin.sum_univ_two] using hy.2
    funext i
    fin_cases i
    · change x 0 = y 0
      linarith
    · exact he
  · intro t ht
    refine ⟨![1-t,t], ⟨?_, by simp⟩, rfl⟩
    exact Fin.forall_fin_two.mpr ⟨sub_nonneg.mpr ht.2,ht.1⟩

private theorem simplex_interval_rim :
    (fun x : Fin 2 → ℝ => x 1) '' stdSimplexBoundary 1 = ({0,1} : Set ℝ) := by
  ext t
  constructor
  · rintro ⟨x,⟨hx,j,hj⟩,rfl⟩
    have hs : x 0 + x 1 = 1 := (Fin.sum_univ_two x).symm.trans hx.2
    change x 1 = 0 ∨ x 1 = 1
    fin_cases j
    · change x 0 = 0 at hj
      exact Or.inr (by simpa only [hj, zero_add] using hs)
    · exact Or.inl hj
  · rintro (rfl | rfl)
    · refine ⟨![1,0], ⟨⟨?_, by simp⟩,1,by simp⟩,by simp⟩
      exact Fin.forall_fin_two.mpr ⟨by norm_num,by norm_num⟩
    · refine ⟨![0,1], ⟨⟨?_, by simp⟩,0,by simp⟩,by simp⟩
      exact Fin.forall_fin_two.mpr ⟨by norm_num,by norm_num⟩

private theorem edge_projection_chart (l : Bool) (e : EdgeId) :
    IsPLHomeomorphOn physicalProjection (edgeBody l e)
      (physicalProjection '' edgeBody l e) := by
  have hb := actual_edge_isPLBall l e
  have hi : InjOn physicalProjection (edgeBody l e) :=
    physicalProjection_injOn_surface.mono (fun _ hx =>
      macroCarrier_subset_surface (valid_zero (colour e)) (stage l) (root_mem hx))
  have hp : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hb.isPolyhedron
    (hp.mono_of_isPolyhedron hb.isPolyhedron (subset_univ _)) hi.bijOn_image

private theorem param_registered_rim (l : Bool) (u : EdgeOccurrence) :
    param l (row u).kind '' ({0,1} : Set ℝ) = zeros l u := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases ht with rfl | rfl
    · refine ⟨false,?_⟩
      simpa only [paramEnd,Bool.false_eq_true,if_false,point_eq] using
        param_end l (row u).kind false
    · refine ⟨true,?_⟩
      simpa only [paramEnd,if_true,point_eq] using param_end l (row u).kind true
  · rintro ⟨b,rfl⟩
    refine ⟨paramEnd b,?_,?_⟩
    · cases b <;> simp [paramEnd]
    · rw [param_end,point_eq]

/-- The entire registered edge, with precisely its two original endpoints.
This is not merely the disjoint collection of its elementary unit segments. -/
theorem actual_edge_cell (l : Bool) (u : EdgeOccurrence) :
    IsPLCellOn 1 (physicalProjection '' carrier l u)
      (physicalProjection '' zeros l u) := by
  let q : (Fin 2 → ℝ) → E3 :=
    (physicalProjection ∘ param l (row u).kind) ∘ fun x => x 1
  have hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 2))
      (physicalProjection '' carrier l u) :=
    simplex_interval_chart.trans ((param_chart l (row u).kind).trans
      (edge_projection_chart l (row u).kind))
  have hr : q '' stdSimplexBoundary 1 = physicalProjection '' zeros l u := by
    change ((physicalProjection ∘ param l (row u).kind) ∘ fun x : Fin 2 → ℝ => x 1) ''
      stdSimplexBoundary 1 = _
    rw [image_comp,image_comp,simplex_interval_rim,param_registered_rim]
  rw [←hr]
  exact isPLCellOn_id_of_isPLBall hq

/-- The shared two-cell and its whole registered intrinsic rim. -/
theorem actual_face_cell (s : Stage) (c : Context) (f : FacesIn c) :
    IsPLCellOn 2 (physicalFace s f.val) (physicalRim s f.val) :=
  R148CertifiedPhysicalRims.actual_face_cell s c f

/-- Each of the eight original macro bodies is an actual three-cell. -/
theorem actual_macro_cell (s : Stage) (i : Fin 4) :
    IsPLCellOn 3 (physicalProjection '' macroCarrier (0,i) (3+s.val))
      (frontier (physicalProjection '' macroCarrier (0,i) (3+s.val))) := by
  have hb : IsPLBall 3 (physicalProjection '' macroCarrier (0,i) (3+s.val)) := by
    fin_cases s
    · rw [macroCarrier_zero]
      exact BingActualMacroShelling.macro_three_isPLBall i
    · rw [macroCarrier_zero]
      exact BingActualMacroShelling.macro_four_isPLBall i
  obtain ⟨q,hq⟩ := hb
  have hr := IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hq
  rw [←hr]
  exact isPLCellOn_id_of_isPLBall hq

/-- The parent cell's specified boundary is the union of all registered faces. -/
theorem actual_parent_cell (s : Stage) (c : Context) :
    IsPLCellOn 3 (physicalParent s c) (⋃ f : FacesIn c,physicalFace s f.val) := by
  have h := actual_macro_cell s (sourceColour c)
  change IsPLCellOn 3 (physicalParent s c) (frontier (physicalParent s c)) at h
  rwa [R148CertifiedPhysicalRims.parent_frontier] at h

private theorem euclidean_cell_chart {d : ℕ} {S B : Set E3} (h : IsPLCellOn d S B) :
    ∃ q : (Fin (d+1) → ℝ) → E3,
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin (d+1))) S ∧ q '' stdSimplexBoundary d = B := by
  obtain ⟨P,r,u,hr,hu,hS,hB⟩ := h
  have hp : IsPolyhedron P := (show IsPLBall d P from ⟨r,hr⟩).isPolyhedron
  have hupu : IsPLHomeomorphOn u P (u '' P) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp
      (isPLOn_iff_isPiecewiseAffineOn.mp hu.isPLOn) hu.injOn.bijOn_image
  refine ⟨u ∘ r,?_,?_⟩
  · rw [hS]
    exact hr.trans hupu
  · rw [image_comp]
    exact hB.symm

/-- Translation transports both the cell and its intrinsic rim. -/
theorem translate_cell {d : ℕ} {S B : Set E3} (v : E3) (h : IsPLCellOn d S B) :
    IsPLCellOn d ((fun x => v+x) '' S) ((fun x => v+x) '' B) := by
  obtain ⟨q,hq,hr⟩ := euclidean_cell_chart h
  have hp : IsPolyhedron S := (show IsPLBall d S from ⟨q,hq⟩).isPolyhedron
  let A : E3 →ᵃ[ℝ] E3 := AffineMap.const ℝ E3 v + AffineMap.id ℝ E3
  have ha : IsPiecewiseAffineOn (fun x : E3 => v+x) univ :=
    isPiecewiseAffineOn_of_affine A isOpen_univ
  have hi : InjOn (fun x : E3 => v+x) S := fun _ _ _ _ he => add_left_cancel he
  have ht : IsPLHomeomorphOn (fun x : E3 => v+x) S ((fun x => v+x) '' S) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp
      (ha.mono_of_isPolyhedron hp (subset_univ _)) hi.bijOn_image
  have hc := isPLCellOn_id_of_isPLBall (hq.trans ht)
  simpa only [image_comp,hr] using hc

/-- Literal physical translation formula, with exactly the integral N iterate. -/
theorem physical_macro_translate_image (t : Z4)
    (a : R148LiteralMacroVertexOracle.Address) (n : ℕ) :
    physicalProjection '' macroCarrier (translateRoot t a) n =
      (fun y => physicalProjection (latticeVec (linearIter t n)) + y) ''
        (physicalProjection '' macroCarrier a n) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨physicalProjection (x-latticeVec (linearIter t n)),
      ⟨_,(macroCarrier_translate_mem t a n x).mp hx,rfl⟩,?_⟩
    rw [map_sub]
    abel
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨latticeVec (linearIter t n)+x,?_,map_add _ _ _⟩
    apply (macroCarrier_translate_mem t a n _).mpr
    have he : latticeVec (linearIter t n)+x-latticeVec (linearIter t n)=x := by abel
    simpa only [he] using hx

/-- No restriction on the anchor is needed for the translated body itself. -/
theorem actual_translated_macro_cell (t : Z4) (s : Stage) (i : Fin 4) :
    IsPLCellOn 3 (physicalProjection '' macroCarrier (t,i) (3+s.val))
      (frontier (physicalProjection '' macroCarrier (t,i) (3+s.val))) := by
  have h := translate_cell (physicalProjection (latticeVec (linearIter t (3+s.val))))
    (actual_macro_cell s i)
  rw [h.boundary_eq_frontier] at h
  rw [←physical_macro_translate_image] at h
  simpa only [translateRoot,add_zero] using h

end RauzyN4.BingActualIntrinsicCellInstances
