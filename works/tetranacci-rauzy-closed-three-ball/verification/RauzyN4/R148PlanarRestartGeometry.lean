import RauzyN4.R148RegionalWallDrawing
import RauzyN4.BingMarkedSquareCharts

/-! The whole regional census, graph and vertices in the reader's
two-dimensional Euclidean space, for the original reference and any restart. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148PlanarRestartGeometry
open PlanarMesh PlanarOriginalGlobalPatch PlanarOriginalWallLevels PlanarOriginalWallRegions
open PlanarOriginalFixedReference R148RegionalWallDrawing R148LiteralFrameRealization
open BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def planeCoords : (ℝ × ℝ) ≃L[ℝ] MeshPlane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

def square : Set MeshPlane := planeCoords '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

theorem square_ball : IsPLBall 2 square := by
  let C := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have ball : IsPLBall 2 C := isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc zero_lt_one)
  have pl : IsPLHomeomorphOn planeCoords C (planeCoords '' C) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn ball.isPolyhedron
      ((isPiecewiseAffineOn_of_affine planeCoords.toLinearEquiv.toAffineEquiv.toAffineMap isOpen_univ).mono_of_isPolyhedron
        ball.isPolyhedron (subset_univ _)) planeCoords.injective.injOn.bijOn_image
  exact ball.of_isPLHomeomorphOn pl

/-- The fine face interiors avoid the entire fine graph. The reader's
planar disk, embedding, whole plane cells, skeleton and vertices are produced
simultaneously before selecting a path or orienting darts. -/
theorem planar_region (d j N : ℕ) (le : N ≤ j) (T : MeshPatch E3) (H : E3 → E3)
    (hH : IsPLHomeomorphOn H (A d).carrier T.carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (c : T.C) :
    let P := regionalPatch d j T H c
    ∃ (embed : MeshPlane → E3) (draw : E3 → MeshPlane),
      IsPLHomeomorphOn embed square (T.X.disk c) ∧ embed '' frontier square = T.rim c ∧
      IsPLHomeomorphOn draw P.carrier square ∧
      (⋃ w : Region d j T H c, draw '' body w.val.val) = square ∧
      (∀ w : Region d j T H c, IsPLBall 2 (draw '' body w.val.val) ∧
        frontier (draw '' body w.val.val) = draw '' (skel 2 ∩ body w.val.val) ∧
        Disjoint (interior (draw '' body w.val.val)) (draw '' P.graph)) ∧
      embed '' (draw '' P.graph) = T.X.disk c ∩ H '' (A d).skeleton j ∧
      embed '' (draw '' P.ports) = T.X.disk c ∩ H '' (A d).vertices j ∧
      ∀ w : Region d j T H c, embed '' (draw '' body w.val.val) = H '' (A d).closedFace j w.val := by
  classical
  letI := finite_wall_faces g d j
  let F (w : Region d j T H c) := w.val.val
  let inj : Function.Injective F := Subtype.val_injective.comp Subtype.val_injective
  let P := patch F inj
  let D := H ∘ back j
  obtain ⟨p,hp⟩ := square_ball
  let embed := T.X.chart c ∘ Function.invFunOn p (stdSimplex ℝ (Fin 3))
  have ep : IsPLHomeomorphOn embed square (T.X.disk c) := hp.symm.trans (T.X.chart_pl c)
  have oldRim : embed '' frontier square = T.rim c := by
    rw [← hp.image_stdSimplexBoundary_eq_frontier (n := 1),←Set.image_comp]
    exact (hp.trans ep).image_stdSimplexBoundary_congr (T.X.chart_pl c)
  let draw := Function.invFunOn embed square ∘ D
  obtain ⟨dp,dg,dv,dc⟩ := regional_drawing d j N le T H hH gr c
  have drawPL : IsPLHomeomorphOn draw P.carrier square := dp.trans ep.symm
  have act (S : Set E3) (sub : S ⊆ P.carrier) : embed '' (draw '' S) = D '' S := by
    rw [Set.image_image]
    exact image_congr fun x hx => ep.bijOn.invOn_invFunOn.2 (dp.bijOn.mapsTo (sub hx))
  have whole (w : Region d j T H c) : body (F w) ⊆ P.carrier :=
    subset_iUnion (fun u => body (F u)) w
  have cells (w : Region d j T H c) :
      IsPLBall 2 (draw '' body (F w)) ∧
      frontier (draw '' body (F w)) = draw '' (skel 2 ∩ body (F w)) ∧
      Disjoint (interior (draw '' body (F w))) (draw '' P.graph) := by
    obtain ⟨q,hq,rim⟩ := disk_data (F w)
    have rawBall : IsPLBall 2 (body (F w)) := ⟨q,hq⟩
    have cellPL := drawPL.restrict rawBall.isPolyhedron (whole w)
    have boundary : frontier (draw '' body (F w)) = draw '' (skel 2 ∩ body (F w)) := by
      calc
        _ = (draw ∘ q) '' stdSimplexBoundary 2 :=
          ((hq.trans cellPL).image_stdSimplexBoundary_eq_frontier (n := 1)).symm
        _ = draw '' (q '' stdSimplexBoundary 2) := Set.image_comp _ _ _
        _ = _ := congrArg (fun S : Set E3 => draw '' S) rim
    refine ⟨rawBall.of_isPLHomeomorphOn cellPL,boundary,disjoint_left.mpr ?_⟩
    rintro y inner ⟨x,hx,ex⟩
    obtain ⟨u,hu,eu⟩ := interior_subset inner
    have ux : u=x := drawPL.bijOn.injOn (whole w hu) (P.graph_carrier hx) (eu.trans ex.symm)
    have front : y ∈ frontier (draw '' body (F w)) := boundary.symm.subset
      ⟨x,⟨patch_graph F inj hx,ux ▸ hu⟩,ex⟩
    exact (mem_interior_iff_notMem_frontier (interior_subset inner)).mp inner front
  have ports : P.ports ⊆ P.carrier := by
    rintro _ ⟨i,b,rfl⟩
    have t : portParam b ∈ Icc (0:ℝ) 1 := by cases b <;> norm_num [portParam]
    exact P.graph_carrier (mem_iUnion.mpr ⟨i,(P.X.arc_pl i).bijOn.mapsTo t⟩)
  have covers : (⋃ w : Region d j T H c, draw '' body (F w)) = square := calc
    _ = draw '' (⋃ w : Region d j T H c, body (F w)) := Set.image_iUnion.symm
    _ = _ := drawPL.image_eq
  exact ⟨embed,draw,ep,oldRim,drawPL,covers,cells,(act _ P.graph_carrier).trans dg,
    (act _ ports).trans dv,fun w => (act _ (whole w)).trans (dc w)⟩

end RauzyN4.R148PlanarRestartGeometry
